import Classification.OctalScan

namespace Classification.Octal.Envelope

variable {a c d c' d' B i j x y H V W n Q J L R : Nat}

/-- Local estimate on an absolute interval of clocks with a fixed
    position threshold. The input can enter at any time in the interval. -/
def Block (a c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤i → j≤J+L → x≤B+H → Tagged a c d i x → Track c d i x j y →
    y≤B+V ∧ (j=J+L → y≤B+W)

theorem excessPhase (balance : c'+d=c+O.s B+d') (le : B≤x) :
    phase c d i x=phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d=c+O.s B+d')
    (inject : ∀ z<B, z+O.s z+c≤B+H+d)
    (small : x≤B+H) (tag : Tagged a c d i x)
    (p : Track c d i x j y) (top : B≤y) :
    ∃ k v, v≤H ∧ Tagged a c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction p with
  | start =>
    unfold Tagged at tag
    rw [excessPhase balance top] at tag
    exact ⟨i,x-B,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v<B
    · have b := inject v before
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase balance top] at g
      exact ⟨t+1,w-B,by omega,g,.start⟩
    have low : B≤v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := O.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (balance : c'+(d+O.s Q)=c+O.s B+d')
    (inject : ∀ z<B, z+O.s z+c≤B+H+(d+O.s Q))
    (g : Bound a c' d' (8^n) H V W) :
    Block a c d (Q*8^n) (8^n) B H V W := by
  intro i j x y hi hj small tag p
  by_cases top : B≤y
  · have lo := p.time
    have hp : Track c d (Q*8^n+(i-Q*8^n)) x (Q*8^n+(j-Q*8^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact p
    have tagged : Tagged a c (d+O.s Q) (i-Q*8^n) x := by
      unfold Tagged
      rw [← originPhase,Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (R=0) or advance at a fixed speed. -/
theorem concat (step : W≤R+H)
    (blocks : ∀ t≤n, Block a c d (J+t*L) L (B+t*R) H V W) :
    Block a c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag p
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L≤i
    · have u := right late hj (by omega) tag p
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j<J+(n+1)*L
    · have b := left hi (by omega) hx tag p
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := p.cutAt (by omega : i≤J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (l.tagged tag) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

/-- A peak and return estimate on a word works at every longer
    power of eight, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (hm : n≤m)
    (localRule : ∀ b, Bound a c b (8^n) H V H) :
    Bound a c d (8^m) H V H := by
  let t := 8^(m-n)-1
  have size : (t+1)*8^n=8^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<8)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤t) :
      Block a c d (0+q*8^n) (8^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+O.s q) _ _ (localRule _)
    · rw [O.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Octal.Envelope

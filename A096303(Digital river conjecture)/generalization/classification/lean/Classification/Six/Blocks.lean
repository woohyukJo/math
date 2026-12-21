import Classification.Six.Track

namespace Classification.Six

variable {a c d i j x y c' d' B H V W n Q J L r : Nat}

theorem excessPhase (balance : c'+d=c+R.s B+d') (le : B≤x) :
    phase c d i x=phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

/-- A nonempty base-six suffix makes the removed clock prefix even,
    preserving the position in the alternating pair. -/
theorem Tagged.removeClock (tag : Tagged a c d (Q*6^n+i) x) (hn : 1≤n) :
    Tagged a c (d+R.s Q) i x := by
  have even : 2 ∣ Q*6^n :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 6^1)
      (Nat.pow_dvd_pow 6 hn)) Q
  unfold Tagged side at tag
  rw [originPhase,show (Q*6^n+i)%2=i%2 by omega] at tag
  exact tag

theorem Tagged.excess (tag : Tagged a c d i x) (balance : c'+d=c+R.s B+d')
    (top : B≤x) : Tagged a c' d' i (x-B) := by
  unfold Tagged at tag
  rw [excessPhase balance top] at tag
  exact tag

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d=c+R.s B+d')
    (inject : ∀ z<B, z+R.s z+c≤B+H+d)
    (small : x≤B+H) (tag : Tagged a c d i x)
    (path : Track c d i x j y) (top : B≤y) :
    ∃ k v, i≤k ∧ v≤H ∧ Tagged a c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction path with
  | start =>
    exact ⟨i,x-B,Nat.le_refl _,by omega,tag.excess balance top,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v<B
    · have b := inject v before
      have g := (Track.step past step e).tagged tag
      have := past.time
      exact ⟨t+1,w-B,by omega,by omega,g.excess balance top,.start⟩
    have low : B≤v := by omega
    obtain ⟨k,z,lo,sz,h,r⟩ := ih low
    have b := R.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,lo,sz,h,.step r (by omega) e⟩

theorem translate (hn : 1≤n) (balance : c'+(d+R.s Q)=c+R.s B+d')
    (inject : ∀ z<B, z+R.s z+c≤B+H+(d+R.s Q))
    (g : Bound a c' d' (6^n) H V W) :
    Block a c d (Q*6^n) (6^n) B H V W := by
  intro i j x y hi hj small tag path
  by_cases top : B≤y
  · have lo := path.time
    have hp : Track c d (Q*6^n+(i-Q*6^n)) x (Q*6^n+(j-Q*6^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact path
    have tagged : Tagged a c (d+R.s Q) (i-Q*6^n) x := by
      apply Tagged.removeClock (Q:=Q) (n:=n) _ hn
      rw [Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,_,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (r=0) or advance at a fixed speed. -/
theorem concat (step : W≤r+H)
    (blocks : ∀ t≤n, Block a c d (J+t*L) L (B+t*r) H V W) :
    Block a c d J ((n+1)*L) B H (n*r+V) (n*r+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag path
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L≤i
    · have u := right late hj (by omega) tag path
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j<J+(n+1)*L
    · have b := left hi (by omega) hx tag path
      rw [Nat.succ_mul n r]
      omega
    obtain ⟨z,l,rest⟩ := path.cutAt (by omega : i≤J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n r];omega) (l.tagged tag) rest
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

/-- A peak and return estimate on a word works at every longer
    power of six, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (pos : 1≤n) (hm : n≤m)
    (localRule : ∀ b, Bound a c (d+b) (6^n) H V H) :
    Bound a c d (6^m) H V H := by
  let t := 6^(m-n)-1
  have size : (t+1)*6^n=6^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<6)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤t) :
      Block a c d (0+q*6^n) (6^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+R.s q) pos _ _ (localRule _)
    · rw [R.s_zero];omega
    intro;omega
  have g := concat (r:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Six

import Classification.Decimal.Path

namespace Classification.Decimal.Envelope

def phase (c d i x : Nat) := (i+1+d+8*(x+c))%9
def Tagged (c d i x : Nat) := (phase c d i x)%3≠0

/-- Nonnegative path with an upper inequality at coefficient c-d.
    The phase still doubles exactly, even for a translated path. -/
inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+D.s j+d≤y+D.s y+c)
      (update : phase c d (j+1) z=2*phase c d j y%9) :
      Track c d i x (j+1) z

variable {c d i j k x y z : Nat}

theorem Track.time (p : Track c d i x j y) : i≤j := by
  induction p with
  | start => omega
  | step => omega

theorem Track.tagged (p : Track c d i x j y) (tag : Tagged c d i x) :
    Tagged c d j y := by
  induction p with
  | start => exact tag
  | @step k v w _ _ e ih =>
    unfold Tagged at ih ⊢
    rw [e]
    have bound : phase c d k v<9 := Nat.mod_lt _ (by decide)
    omega

theorem phases (tag : Tagged c d i x) : phase c d i x∈[1,2,4,5,7,8] := by
  have bound : phase c d i x<9 := Nat.mod_lt _ (by decide)
  unfold Tagged at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Track.same (p : Track c d i x j y) (e : j=i) : y=x := by
  cases p with
  | start => rfl
  | step t _ _ => have := t.time;omega

theorem Track.append (p : Track c d i x j y) (q : Track c d j y k z) :
    Track c d i x k z := by
  induction q with
  | start => exact p
  | step _ le e ih => exact .step ih le e

theorem Track.cutAt (p : Track c d i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ v, Track c d i x k v ∧ Track c d k v j y := by
  induction p with
  | start =>
    rw [show k=i by omega];exact ⟨_,.start,.start⟩
  | @step t v w past le e ih =>
    by_cases g : k≤t
    · obtain ⟨z,q,r⟩ := ih g
      exact ⟨z,q,.step r le e⟩
    rw [show k=t+1 by omega];exact ⟨_,.step past le e,.start⟩

theorem fromPath (p : Ascend.Path c i x j y) : Track c 0 i x j y := by
  induction p with
  | refl => exact .start
  | @step i x y j z e _ ih =>
    apply Track.append (j:=i+1) (y:=y) _ ih
    apply Track.step .start (by omega)
    have := residue x
    have := residue i
    unfold phase;omega

/-- Any segment starting at any clock, with the stated initial height.
    The end allowance also applies to a fresh start at the last clock. -/
def Bound (c d N H V W : Nat) :=
  ∀ {i j x y}, j≤N → x≤H → Tagged c d i x → Track c d i x j y →
    y≤V ∧ (j=N → y≤W)

theorem previous {n : Nat} (p : Track c d i x n y) (eq : n=j+1) (lt : i<n) :
    ∃ z, Track c d i x j z ∧ y+D.s j+d≤z+D.s z+c ∧
      phase c d (j+1) y=2*phase c d j z%9 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*10^n+i) x=phase c (d+D.s Q) i x := by
  have r := Nat.mul_mod Q (10^n) 9
  rw [power n,Nat.mul_one,Nat.mod_mod] at r
  have := residue Q
  unfold phase;omega

/-- A prefix removed from the clock contributes only its digit sum.
    Here j is the local output clock. -/
theorem removeClock {Q n : Nat}
    (p : Track c d (Q*10^n+i) x (Q*10^n+j) y) (lim : j≤10^n) :
    Track c (d+D.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i=0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : D.s (Q*10^n+j)=D.s Q+D.s j := D.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*10^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

variable {c' d' B H V W n Q J L R : Nat}

/-- Local estimate on an absolute interval of clocks with a fixed
    position threshold. The input can enter at any time in the interval. -/
def Block (c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤i → j≤J+L → x≤B+H → Tagged c d i x → Track c d i x j y →
    y≤B+V ∧ (j=J+L → y≤B+W)

theorem excessPhase (balance : c'+d=c+D.s B+d') (le : B≤x) :
    phase c d i x=phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d=c+D.s B+d')
    (inject : ∀ z<B, z+D.s z+c≤B+H+d)
    (small : x≤B+H) (tag : Tagged c d i x)
    (p : Track c d i x j y) (top : B≤y) :
    ∃ k v, v≤H ∧ Tagged c' d' k v ∧ Track c' d' k v j (y-B) := by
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
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (balance : c'+(d+D.s Q)=c+D.s B+d')
    (inject : ∀ z<B, z+D.s z+c≤B+H+(d+D.s Q))
    (g : Bound c' d' (10^n) H V W) :
    Block c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag p
  by_cases top : B≤y
  · have lo := p.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact p
    have tagged : Tagged c (d+D.s Q) (i-Q*10^n) x := by
      unfold Tagged
      rw [← originPhase,Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (R=0) or advance at a fixed speed. -/
theorem concat (step : W≤R+H)
    (blocks : ∀ t≤n, Block c d (J+t*L) L (B+t*R) H V W) :
    Block c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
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
    power of ten, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (hm : n≤m)
    (localRule : ∀ b, Bound c b (10^n) H V H) :
    Bound c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤t) :
      Block c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+D.s q) _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.Envelope

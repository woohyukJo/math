import Classification.OctalPrice

namespace Classification.Octal.Cost

variable {a k x y t l : Nat} {f : Nat → Nat}

/-- A potential on [0,8^k). Every admissible jump also pays for
    every shorter displacement, including a clipped last jump. -/
structure Valid (a k : Nat) (f : Nat → Nat) : Prop where
  zero : f 0=0
  mono : ∀ {x y}, x≤y → y<8^k → f x≤f y
  step : ∀ {x y l}, x<y → y<8^k → y≤x+l → jump a l=true →
    Pays l (price k (O.s x)) (f y-f x)

theorem nearJump (a t : Nat) : ∃ l, t≤l ∧ l≤t+3 ∧ jump a l=true := by
  have h : jump a t=true ∨ jump a (t+1)=true ∨ jump a (t+2)=true ∨ jump a (t+3)=true := by
    unfold jump
    by_cases e : a=1
    · simp only [e,if_true,Bool.or_eq_true,beq_iff_eq];omega
    simp only [if_neg e,Bool.or_eq_true,beq_iff_eq];omega
  rcases h with h|h|h|h
  · exact ⟨t,by omega,by omega,h⟩
  · exact ⟨t+1,by omega,by omega,h⟩
  · exact ⟨t+2,by omega,by omega,h⟩
  exact ⟨t+3,by omega,by omega,h⟩

theorem Valid.increment (v : Valid a k f) (small : x+1<8^k) :
    f (x+1)≤f x+2*price k (O.s x) := by
  obtain ⟨l,lo,hi,j⟩ := nearJump a 1
  have := ((v.step (show x<x+1 by omega) small (by omega : x+1≤x+l) j).length hi).linear
  omega

theorem Valid.linear (v : Valid a k f) (lim : x<8^k) : f x≤T*D^k*(2*x) := by
  induction x with
  | zero => rw [v.zero];omega
  | succ x ih =>
    have h := v.increment lim
    have bound : O.s x≤7*k := O.lowDigits k x (by change x<8^k;omega)
    have g := cheaper (Nat.zero_le _) bound
    rw [priceTop] at g
    have := ih (by omega)
    rw [Nat.mul_succ 2,Nat.mul_add];omega

theorem seedZero (ha : a=1 ∨ a=2) : seed a 0=0 := by
  rcases ha with rfl|rfl
  · exact baseChecks.1
  exact baseChecks.2.1

theorem seedLast (ha : a=1 ∨ a=2) : seed a 511=seedEnd a := by
  rcases ha with rfl|rfl
  · exact baseChecks.2.2.1
  exact baseChecks.2.2.2.1

theorem seedMono (ha : a=1 ∨ a=2) (le : x≤y) (lim : y≤511) :
    seed a x≤seed a y := by
  have chk : checkSeed a=true := by
    rcases ha with rfl|rfl
    · exact baseChecks.2.2.2.2.1
    exact baseChecks.2.2.2.2.2.1
  simp only [checkSeed,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at chk
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) ((chk y (by omega)).resolve_right (by omega))

theorem seedCost (ha : a=1 ∨ a=2) (lt : x<y) (lim : y≤511)
    (reach : y≤x+l) (j : jump a l=true) :
    Pays l (price 3 (O.s x)) (D^3*seed a y-D^3*seed a x) := by
  rw [← Nat.mul_sub]
  by_cases short : l<64
  · have chk : (List.range 512).all (jumpsAt a)=true := by
      rcases ha with rfl|rfl
      · exact allFirst
      exact allSecond
    rw [List.all_eq_true] at chk
    have g := chk x (List.mem_range.mpr (by omega))
    simp only [jumpsAt,List.all_eq_true,List.mem_range] at g
    have h := g l short
    rw [decide_eq_true (by omega : 0<l),j,← digEq x (by omega)] at h
    have q : Pays l (price 3 (O.s x)) (D^3*(seed a (min 511 (x+l))-seed a x)) :=
      by unfold Pays;exact of_decide_eq_true h
    exact q.weaken (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (seedMono ha (by omega) (by omega)) _)) (Nat.le_refl _)
  have g : Pays 64 (price 3 21) (D^3*407048) := by unfold Pays;decide +kernel
  have w := seedMono ha lim (Nat.le_refl _)
  rw [seedLast ha] at w
  have b : O.s x≤7*3 := O.lowDigits 3 _ (by change x<512;omega)
  exact (g.length (by omega : 64≤l)).weaken
    (Nat.mul_le_mul_left _ (by unfold seedEnd at w;split at w <;> omega))
    (cheaper b (Nat.le_refl _))

theorem seedValid (ha : a=1 ∨ a=2) : Valid a 3 (fun x => D^3*seed a x) := by
  refine ⟨by rw [seedZero ha,Nat.mul_zero],?_,?_⟩
  · intro x y le lim
    exact Nat.mul_le_mul_left _ (seedMono ha le (by omega))
  intro x y l lt lim reach j
  exact seedCost ha lt (by omega) reach j

end Classification.Octal.Cost

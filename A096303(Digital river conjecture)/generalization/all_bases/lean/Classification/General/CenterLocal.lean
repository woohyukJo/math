import Classification.General.CenterPull

/-! The signed coordinate relative to a cell center. In the common
right half, all orders at least sixteen use the same lower inequality
on negative inputs and exactly the same rule on nonnegative ones. -/
namespace Classification.General.Center

variable {b k p : Nat} {x y i : Int} {J : Job} {xs : List Box}

def rhs (b k : Nat) (a i x : Int) := x+sigma b k x+a-sigma b k i

def Step (b k : Nat) (a i x y : Int) :=
  rhs b k a i x ≤ y ∧ ((k=16 ∧ x<0) ∨ y=rhs b k a i x)

theorem Q_big (hb : 11 ≤ b) : 100*b ≤ Q b := by
  have mul := Nat.mul_le_mul hb hb
  have h : 100 ≤ b^2 := by rw [Nat.pow_two]; omega
  exact Nat.mul_le_mul_right b h

theorem sigma_pos (hb : 2 ≤ b) (low : 0 ≤ x) (top : x < Q b) :
    sigma b k x = digits b x.toNat := by
  rw [sigma,if_pos low,sum3_eq hb (by omega : x.toNat < Q b)]

theorem sigma_neg (hb : 2 ≤ b) (low : -↑(Q b) ≤ x) (top : x < 0) :
    sigma b k x = ↑((b-1)*k)-1-digits b (-1-x).toNat := by
  rw [sigma,if_neg (by omega : ¬ 0 ≤ x),sum3_eq hb (by omega : (-1-x).toNat < Q b)]

theorem sigma_complement (hb : 2 ≤ b) (low : -↑(Q b) ≤ x) (top : x < 0) :
    sigma b k x = (digits b (x+Q b).toNat : Int)+↑((b-1)*k)-1-3*↑(b-1 : Nat) := by
  have h := digits_complement hb 3 (-1-x).toNat (by change _ < Q b; omega)
  rw [show b^3-1-(-1-x).toNat = (x+Q b).toNat by change Q b-1-_ = _; omega] at h
  rw [sigma_neg hb low top]
  omega

theorem sigma_bounds (hb : 2 ≤ b) (lower : 3 ≤ k) (upper : k ≤ 16)
    (lo : -↑(Q b) ≤ x) (hi : x < Q b) : -1 ≤ sigma b k x ∧ sigma b k x ≤ 16*↑(b-1 : Nat) := by
  have first := Nat.mul_le_mul_left (b-1) lower
  have last := Nat.mul_le_mul_left (b-1) upper
  by_cases h : x < 0
  · have h' := sigma_complement (k:=k) hb lo h
    have := sigma_neg (k:=k) hb lo h
    omega
  rw [sigma_pos hb (by omega) hi]
  have := digits_power_bound hb (k:=3) (x:=x.toNat) (by change _ < Q b; omega)
  omega

theorem step_lower (hb : 11 ≤ J.b) (price : -↑J.b ≤ J.a)
    (lower : 3 ≤ k) (upper : k ≤ 16)
    (lo : -↑(Q J.b) ≤ x) (hi : x < Q J.b)
    (clock : -↑(Q J.b) ≤ i) (time : i < Q J.b) (step : Step J.b k J.a i x y) :
    -4*↑(Q J.b) ≤ y := by
  have base : 2 ≤ J.b := by omega
  have := (sigma_bounds base lower upper lo hi).1
  have := (sigma_bounds base lower upper clock time).2
  have := Q_big hb
  have h := step.1
  unfold rhs at h
  omega

theorem mod_Q (hb : 2 ≤ b) : (↑(Q b) : Int)%↑(b-1 : Nat) = 1%↑(b-1 : Nat) := by
  have eq : digits b (Q b) = 1 := by
    simpa only [Nat.one_mul] using (digits_shift hb 1 3).trans (digits_small hb 1 hb)
  have mod := digits_mod hb (Q b)
  rw [eq] at mod
  rw [← Int.ofNat_emod,← mod,Int.ofNat_emod,Int.ofNat_one]

theorem covers (hb : 2 ≤ J.b)
    (low : -↑(Q J.b) ≤ x) (top : x < Q J.b)
    (same : x%↑(J.b-1) = J.res p i)
    (step : Step J.b k J.a i x y) (bad : holds xs y) :
    holds (pull J p k i xs) x := by
  obtain ⟨bound,exactly⟩ := step
  unfold rhs at bound exactly
  by_cases pos : 0 ≤ x
  · rw [sigma_pos hb pos top] at bound exactly
    let s := [Box.mk (-4*↑(Q J.b)) (-↑(Q J.b)-1)]
    let adj := -(↑(Q J.b) : Int)+(J.a-sigma J.b k i)+↑((J.b-1)*k)-1-3*↑(J.b-1 : Nat)
    let pre := xs.foldr (inverse J.b ((J.res p i+1)%↑(J.b-1)) (-↑(Q J.b)) adj (k==16)) s
    have eq := exactly.resolve_left (by omega)
    have h := fold_puts (xs:=pre) (shift:=0) (relax:=false) (adj:=J.a-sigma J.b k i)
      hb pos top same (by unfold value; omega : value J.b x+(J.a-sigma J.b k i) ≤ y)
      (.inr (by unfold value; omega)) bad
    rw [Int.zero_add] at h
    exact h
  apply fold_keeps
  have tag : (x+Q J.b)%↑(J.b-1)=(J.res p i+1)%↑(J.b-1) := by
    conv => rhs; rw [Int.add_emod]
    rw [Int.add_emod,mod_Q hb,← same,Int.emod_emod]
  rw [sigma_complement hb low (by omega : x < 0)] at bound exactly
  let adj := -(↑(Q J.b) : Int)+(J.a-sigma J.b k i)+↑((J.b-1)*k)-1-3*↑(J.b-1 : Nat)
  have h := fold_puts (xs:=[Box.mk (-4*↑(Q J.b)) (-↑(Q J.b)-1)]) (shift:=-↑(Q J.b)) (relax:=k==16) (adj:=adj)
    hb (by omega : 0 ≤ x+Q J.b) (by omega) tag
    (by unfold value adj; omega : value J.b (x+Q J.b)+adj ≤ y)
    (by
      rcases exactly with ⟨eq,_⟩|eq
      · exact .inl (by simp [eq])
      · exact .inr (by unfold value adj; omega)) bad
  rw [show -(↑(Q J.b) : Int)+(x+Q J.b)=x by omega] at h
  exact h

end Classification.General.Center

import Classification.General.AlignedLaunch

/-!
A fixed time prefix suffices when the whole coefficient difference
can be removed at once. The shifted endpoint is a one-digit multiple,
so a level with a larger order cannot occur during the final wait.
-/
namespace Classification.General.Launch

open Matched

variable {b h p q I M start : Nat} {C : Int} {X : Nat → Int} {allow : Int → Prop}

theorem Kit.endpoint (kit : Kit b p I M C allow)
    (run : Free b h (C+q) allow X start (b^h)) (dim : h=p+1)
    (hq : 1 ≤ q) (small : q < b)
    (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (lo : start ≤ q*b^p) (init : WaitLevel.Close b 0 h (X (q*b^p))) :
    (↑(b^h : Nat) : Int) ≤ X (b^h) + ↑(q*b^p : Nat) + 1 + ↑(5*((b-1)*p)/4 : Nat) := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  let U := q*b^p
  let E := (b-q)*b^p
  have side : U+E = b^h := by
    unfold U E
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : q ≤ b),dim,Nat.pow_succ']
  have plenty : b^p ≤ E := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt small)
  have full : 0 < U := Nat.mul_pos hq (Nat.pow_pos (by omega))
  have offset : C+q = C+↑(digits b U) := by
    unfold U
    rw [digits_shift hb2,digits_small hb2 _ small]
  have init' : WaitLevel.Close b 0 h (X (U+0)) := init
  obtain ⟨_,Y,k,ge,top,large,order,close⟩ := kit.propagate (E:=E) run offset high
    (Nat.dvd_mul_left _ _) (.inl ⟨rfl,rfl⟩) (by omega) lo (Nat.le_of_eq side)
    (by omega) (Nat.dvd_mul_left _ _) (by omega) (.inl init')
  have same : k=p := by
    have up := order.lower
    by_cases far : h ≤ k
    · have := Nat.pow_le_pow_right (by omega : 0 < b) far
      omega
    omega
  rw [same,side] at close
  unfold WaitLevel.Close at close
  change (↑(b^h : Nat) : Int) ≤ X (b^h) + (U : Int) + _
    + ↑(5*((b-1)*p)/4 : Nat)
  omega

theorem Kit.forces (kit : Kit b h I M C allow)
    (run : Free b h C allow X 0 (b^h))
    (init : WaitLevel.Close b 0 h (X 0)) : False := by
  have charge : Boost b C (coefficient b C 0 0) := by
    simp [coefficient, Boost]
  obtain ⟨j,last,hit⟩ := kit.land (T:=0) (B:=0) (k:=h)
    ⟨Nat.dvd_zero _, .inl ⟨rfl,rfl⟩, Nat.le_refl _⟩ run charge
      (Nat.le_refl _) (by simp) (.inl init)
  have := run.top j (Nat.zero_le _) last
  rw [Nat.zero_add,Nat.zero_add] at hit
  omega

end Classification.General.Launch

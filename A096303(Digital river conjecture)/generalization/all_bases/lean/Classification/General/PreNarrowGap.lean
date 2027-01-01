import Classification.General.PreNarrowRoot

/-!
Turning the discrete crossing into a strict terminal mass gap.
Write S_n=1+z+...+z^(n-1) and F=S_b z^m in unscaled notation.
The saving is
  S_m - z F S_(b-1) = z^b S_m - (F-1) S_b.
The two expansions of S_(b+m) supply the cancellation exactly.
-/
namespace Classification.General.PreNarrow
open Mass

variable {b m n : Nat} {z : Weight}

theorem join (hz : z.Valid) (k n : Nat) :
    geom z (k+n) = geom z k*z.q^n+z.n^k*geom z n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [← Nat.add_assoc,geom_succ hz,ih,geom_succ hz,Nat.pow_add z.n,Nat.pow_succ z.q]
    simp only [Nat.mul_add]
    ac_rfl

theorem head (hz : z.Valid) (hn : 1 ≤ n) :
    geom z n = z.q^(n-1)+z.n*geom z (n-1) := by
  have h := join hz 1 (n-1)
  have one : geom z 1 = 1 := by rw [geom_eq_sum hz,geomSum,geomSum];simp
  rwa [Nat.add_sub_of_le hn,one,Nat.one_mul,Nat.pow_one] at h

theorem head_le (hz : z.Valid) (hn : 1 ≤ n) : z.q^(n-1) ≤ geom z n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (head hz hn).symm)

theorem cap (hz : z.Valid) (hn : 1 ≤ n) : geom z n ≤ n*z.q^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases low : n = 0
    · subst n
      rw [head hz (by decide : 1 ≤ 0+1)]
      simp [geom]
    rw [head hz hn,Nat.add_sub_cancel,Nat.succ_mul,Nat.add_comm (z.q^n)]
    apply Nat.add_le_add_right
    calc
      _ ≤ z.q*(n*z.q^(n-1)) := Nat.mul_le_mul (Nat.le_of_lt hz.2) (ih (by omega))
      _ = _ := by
        rw [Nat.mul_left_comm,← Nat.pow_succ', show (n-1).succ = n by omega]

theorem numerator (hz : z.Valid) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (passed : D b m z ≤ F b m z) : z.q ≤ b*z.n := by
  have plus : z.n^m ≤ z.n*z.q^(m-1) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _))
    rw [← Nat.pow_succ',show (m-1).succ=m by omega]
    exact Nat.le_refl _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.pow_pos (n:=b-1) hz.qpos) (Nat.pow_pos (n:=m-1) hz.qpos))
  calc
    _ = D b m z := by
      rw [D,Nat.mul_left_comm,← Nat.pow_succ',show (m-1).succ=m by omega]
    _ ≤ F b m z := passed
    _ ≤ b*z.q^(b-1)*(z.n*z.q^(m-1)) := Nat.mul_le_mul (cap hz (by omega)) plus
    _ = _ := by ac_rfl

theorem error_budget (hz : z.Valid) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (passed : D b m z ≤ F b m z) (small : b*b^b*(F b m z-D b m z) < D b m z) :
    (F b m z-D b m z)*b < z.n^b * geom z m := by
  apply Nat.lt_of_mul_lt_mul_left (a:=b^b)
  have size := numerator hz hb hm passed
  calc
    _ = b*b^b*(F b m z-D b m z) := by ac_rfl
    _ < D b m z := small
    _ = z.q^b*z.q^(m-1) := by
      rw [D,← Nat.pow_add,← Nat.pow_add,show b-1+m=b+(m-1) by omega]
    _ ≤ (b*z.n)^b*geom z m := Nat.mul_le_mul (Nat.pow_le_pow_left size _) (head_le hz hm)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

theorem cancel (hz : z.Valid) (width : m ≤ b) :
    geom z b*z.q^m+z.n^b*geom z m = z.q^m*before z b m+F b m z := by
  rw [← join hz,Nat.add_comm b m,join hz m b,F,before,Nat.mul_left_comm _ (geom z m),
    ← Nat.pow_add z.q,Nat.add_sub_of_le width,Nat.mul_comm (z.n^m)]

theorem mass_gap (hz : z.Valid) (hb : 2 ≤ b) (hm : 1 ≤ m) (width : m < b)
    (passed : D b m z ≤ F b m z) (small : b*b^b*(F b m z-D b m z) < D b m z) :
    F b m z*z.n*before z b (b-1) < D b m z*z.q*before z b m := by
  let T := z.q^(b-1)
  have pos : 0 < T := Nat.pow_pos hz.qpos
  have err : (F b m z-D b m z)*geom z b < z.n^b*geom z m*T := by
    have h := Nat.mul_lt_mul_of_pos_right (error_budget hz hb hm passed small) pos
    rw [Nat.mul_assoc (F _ _ _ - _)] at h
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (cap hz (by omega))) h
  have split : geom z b * D b m z + z.n^b*geom z m*T =
      D b m z*before z b m + F b m z*T := by
    have h := congrArg (·*T) (cancel hz (Nat.le_of_lt width))
    dsimp only at h
    rw [Nat.add_mul,Nat.add_mul] at h
    unfold D
    calc
      _ = geom z b*z.q^m*T+z.n^b*geom z m*T := by unfold T; ac_rfl
      _ = _ := h
      _ = _ := by unfold T; ac_rfl
  have sum : F b m z*geom z b < D b m z*before z b m+F b m z*T := by
    rw [Nat.sub_mul,Nat.mul_comm (D b m z)] at err
    omega
  have result : F b m z*(z.n*geom z (b-1)) < D b m z*before z b m := by
    rw [head hz (by omega : 1 ≤ b), Nat.mul_add] at sum
    unfold T at sum
    omega
  calc
    _ = F b m z*(z.n*geom z (b-1))*z.q := by
      rw [before,show b-(b-1) = 1 by omega,Nat.pow_one]
      ac_rfl
    _ < D b m z*before z b m*z.q := Nat.mul_lt_mul_of_pos_right result hz.qpos
    _ = _ := by ac_rfl

end Classification.General.PreNarrow

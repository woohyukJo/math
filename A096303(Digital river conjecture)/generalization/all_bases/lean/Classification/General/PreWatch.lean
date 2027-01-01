import Classification.General.PrePivot

/-!
At either observation a large positive excess present at the origin
would make the hold too early. Hence only the small-launch part of the
fast terminal alternative is required.
-/
namespace Classification.General.Physical.Pre

open Matched

variable {b i g k J s v lo t n : Nat} {A p : Int} {x : Nat → Nat} {allow : Int → Prop}

/-- Only the two terminal clocks used by the observations are needed. -/
def Ends (b g : Nat) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {n lo : Nat} {p : Int} {x : Nat → Nat},
    (n=b ∨ n=b-1) → lo ≤ n*b^k → 20*x lo ≤ b^(k+1) →
    ExactPortion b g lo (n*b^k) x → allow p → PortionPhase b g lo (n*b^k) x p →
    10*x (n*b^k) ≤ (20+3*b)*b^(k+1) ∨ (b-4)*b^(k+1) ≤ x (n*b^k)

def ShortStart (b g : Nat) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {n J : Nat} {p : Int} {x : Nat → Nat},
    b-1 ≤ n → 5 ≤ J → J < b → ExactPortion b g 0 (n*b^k) x → allow p →
    PortionPhase b g 0 (n*b^k) x p →
    (∀ t ≤ n*b^k, x t < (b-J)*b^(k+1)) → 20*x 0 ≤ b^(k+1)

theorem Fast.short (pass : Fast b g allow) (hb : 128 ≤ b) :
    ∃ H, ∀ k ≥ H, ShortStart b g allow k := by
  obtain ⟨H,M,reach⟩ := pass
  obtain ⟨L,fit⟩ := affine_pow (by omega : 2 ≤ b) 0 (20*M)
  refine ⟨H+L,?_⟩
  intro k hk n J p x time room top run ok phase below
  apply Nat.le_of_not_gt
  intro large
  have size := fit (k+1) (by omega)
  rw [Nat.zero_mul] at size
  have enough : (b-J+1)*b^k ≤ n*b^k := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨t,lt,hit⟩ := reach k (by omega) (b-J) (by omega) (by omega) p (fun t => ↑(x t))
    ok (phase 0 (Nat.le_refl _) (Nat.zero_le _)) (by change (M:Int) ≤ ↑(x 0); omega)
    (fun t l _ => by
      change (x (t+1):Int) = Chart.positive b g t (↑(x t):Int).toNat
      rw [Int.toNat_ofNat]
      exact run t (Nat.zero_le t) (Nat.lt_of_lt_of_le l enough))
  have := below t (Nat.le_trans lt enough)
  change ↑((b-J)*b^(k+1):Nat) ≤ (x t:Int) at hit
  omega

theorem watch (hb : 128 ≤ b) (short : ShortStart b g allow k) (tail : Ends b g allow k)
    (clock : n=b ∨ n=b-1) (room : 5 ≤ J) (top : J < b)
    (order : lo ≤ n*b^k) (start : lo=0 ∨ 20*x lo ≤ b^(k+1))
    (run : ExactPortion b g lo (n*b^k) x) (ok : allow p)
    (phase : PortionPhase b g lo (n*b^k) x p)
    (below : ∀ t, lo ≤ t → t ≤ n*b^k → x t < (b-J)*b^(k+1)) :
    10*x (n*b^k) ≤ (20+3*b)*b^(k+1) := by
  have small : 20*x lo ≤ b^(k+1) := by
    rcases start with rfl|initial
    · exact short (by omega) room top run ok phase (fun t => below t (Nat.zero_le _))
    exact initial
  rcases tail clock order small run ok phase with low|high
  · exact low
  have gap := Nat.mul_le_mul_right (b^(k+1)) (show b-J ≤ b-4 by omega)
  exact False.elim (Nat.not_lt.mpr (Nat.le_trans gap high) (below _ order (Nat.le_refl _)))

theorem translate_below (start : s ≤ v) (endAt : v ≤ t)
    (above : ∀ i, v ≤ i → i ≤ t → J*b^(k+1) ≤ x i)
    (below : ∀ i, v ≤ i → i ≤ t → x i < b^(k+2)) :
    ∀ i, v-s ≤ i → i ≤ t-s → drop s (J*b^(k+1)) x i < (b-J)*b^(k+1) := by
  intro i l u
  have lhs := below (s+i) (by omega) (by omega)
  have rhs := above (s+i) (by omega) (by omega)
  rw [Nat.pow_succ' (n:=k+1)] at lhs
  rw [drop,Nat.sub_mul]
  omega

end Classification.General.Physical.Pre

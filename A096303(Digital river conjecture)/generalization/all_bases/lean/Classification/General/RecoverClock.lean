import Classification.General.RecoverRound

/-! Extending the pre-carry clock range to the top of an order
interval is sound even if entry into the chart occurs strictly later.
Prior negative deficits do not need a height estimate. -/
namespace Classification.General.RecoverEval

open Recover

variable {r : Obstruction.Row} {a v : Int} {K low high W t i R p j len : Nat}
    {focus : Bool} {path : Nat → Int}

theorem after_fail (notSmall : limit r.b focus ≤ v.toNat) (nn : 0 ≤ v) :
    after r.b low focus a len j p v = false := by
  cases len with
  | zero => rw [after,decide_eq_false (by omega : ¬ v < 0)]
  | succ n => rw [after,if_neg (by omega),if_neg (by omega)]

variable (proc : Process r a K W t i R path)
include proc

theorem after_sound (hb : 11 ≤ r.b) (space : R ≤ r.b^5) (lo : low ≤ K)
    (live : ∀ u, W ≤ u → u ≤ W+R → 0 ≤ path u)
    (clock : j+len=R) (phase : Represents r focus p i (W+j))
    (bound : path (W+j) ≤ v) (ok : after r.b low focus a len j p v = true) : False := by
  induction len generalizing j p v with
  | zero =>
    have := live (W+j) (by omega) (by omega)
    rw [after,decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have nz := live (W+j) (by omega) (by omega)
    rw [after,if_neg (by omega : ¬ v < 0)] at ok
    split at ok
    · rename_i fit
      have next := next_bound proc hb phase (by omega) (by omega) lo fit nz bound
      apply ih (by omega : j+1+n=R) _ _ ok
      · rw [← Nat.add_assoc]
        exact phase.next
      rw [← Nat.add_assoc]
      exact next
    exact Bool.false_ne_true ok

theorem before_sound (hb : 11 ≤ r.b) (space : R ≤ r.b^5) (lo : low ≤ K)
    (hi : K ≤ high) (live : ∀ u, W ≤ u → u ≤ W+R → 0 ≤ path u)
    (clock : j+len=W) (size : len ≤ r.b^5) (phase : Represents r focus p i j)
    (bound : t < j → 0 ≤ path j → path j ≤ v)
    (ok : after r.b low focus a R 0
      (before r.b high focus a len p v).2 (before r.b high focus a len p v).1 = true) :
    False := by
  induction len generalizing j p v with
  | zero =>
    rw [Nat.add_zero] at clock
    subst j
    rw [before] at ok
    exact after_sound proc hb space lo live (Nat.zero_add _) phase
      (bound proc.clock (live _ (Nat.le_refl _) (by omega))) ok
  | succ n ih =>
    rw [before] at ok
    split at ok
    · rename_i fit
      apply ih (by omega : j+1+n=W) (by omega) phase.next _ ok
      intro entered _
      have before (h : 0 ≤ path j) : path j ≤ v := by
        by_cases entry : t=j
        · rw [← entry] at h; have := proc.first; omega
        exact bound (by omega) h
      exact first_bound proc hb phase (by omega) (by omega) size hi fit before
    · have fail : after r.b low focus a R 0 p ↑(limit r.b focus) = false :=
        after_fail (r:=r) (by simp) (by omega)
      exact Bool.false_ne_true (fail.symm.trans ok)

theorem trial_sound {J : Job} {s e : Nat}
    (hb : 11 ≤ r.b) (space : R ≤ r.b^5) (lo : (r.b-1)*s ≤ K) (hi : K ≤ (r.b-1)*e)
    (room : (r.b-1)*e+J.E ≤ r.b^5)
    (base : J.b=r.b) (price : J.a=a) (delay : J.R=R)
    (live : ∀ u, W ≤ u → u ≤ W+R → 0 ≤ path u)
    (clock : j+((r.b-1)*e+J.E)=W) (early : j ≤ t) (phase : Represents r focus p i j)
    (ok : trial J s e focus p = true) : False := by
  simp only [trial,base,price,delay] at ok
  exact before_sound proc hb space lo hi live clock room phase (by intro; omega) ok

end Classification.General.RecoverEval

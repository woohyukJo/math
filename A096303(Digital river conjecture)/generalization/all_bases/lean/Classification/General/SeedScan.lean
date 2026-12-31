import Classification.General.SeedFront

/-! Follow any proposed violation of the seed bound. A portion
returning to the restart region after the short prefix is already
covered by the late comparison and can be dropped. -/
namespace Classification.General.SeedEval

open PeakWord

variable {C : Case} {n b t lo hi : Nat} {p c : Int} {x : Nat → Nat} {xs : List Nat}

def Tags (C : Case) (p : Int) :=
  ∀ t, label C.job C.pick t % ↑(C.job.b-1) = ((2:Int)^t*p) % ↑(C.job.b-1)

/-- Keep only starts and states which could still violate the bound. -/
theorem scan_sound (hb : 43 ≤ C.job.b) (cost : C.job.a+1 ≤ 1)
    (test : scan C n t xs = true) (endtime : t+n=C.job.b^3)
    (labels : Tags C p)
    (seg : ExactPortion C.job.b (C.job.a+1) lo hi x)
    (phase : PortionPhase C.job.b (C.job.a+1) lo hi x p)
    (order : lo ≤ hi) (entered : lo ≤ C.job.b^3) (entry : x lo ≤ UnitEval.floor C.job.b)
    (above : ∀ i, lo ≤ i → i ≤ hi → startCell C.job*C.job.b^2 ≤ i →
      UnitEval.floor C.job.b < x i)
    (high : C.job.b^5 < x hi) (live : t ≤ hi)
    (active : lo ≤ t → x t ≤ UnitEval.floor C.job.b ∨ x t ∈ xs) :
    C.job.b^3 ≤ hi ∧
      (x (C.job.b^3) ≤ UnitEval.start C.job.b ∨ x (C.job.b^3)=C.survivor) := by
  have size := UnitEval.room hb
  have len : UnitEval.floor C.job.b ≤ UnitEval.start C.job.b :=
    Nat.mul_le_mul_left _ (by decide : 16 ≤ 17)
  have big := Nat.pow_le_pow_right (by omega : 0 < C.job.b) (by decide : 4 ≤ 5)
  induction n generalizing t xs with
  | zero =>
    rw [Nat.add_zero] at endtime
    subst t
    refine ⟨live,?_⟩
    rcases active entered with small|member
    · exact .inl (by omega)
    rw [scan] at test
    exact of_decide_eq_true (List.all_eq_true.mp test _ member)
  | succ n ih =>
    rw [scan] at test
    split at test
    · rename_i safe
      have bound (l : lo ≤ t) : x t < C.job.b^4 := by
        rcases active l with small|member
        · omega
        exact of_decide_eq_true (List.all_eq_true.mp safe _ member)
      have below : t < hi := by
        by_cases eq : t = hi
        · have := bound (by omega : lo ≤ t)
          rw [eq] at this
          omega
        omega
      apply ih test (by omega) below
      intro enter
      by_cases start : t+1=lo
      · left; rwa [start]
      by_cases small : x (t+1) ≤ UnitEval.floor C.job.b
      · exact .inl small
      have l : lo ≤ t := by omega
      have input : x t ∈ xs ∨
          (t < startCell C.job*C.job.b^2 ∧ x t ≤ UnitEval.floor C.job.b) := by
        rcases active l with clear|mem
        · exact .inr ⟨Nat.lt_of_not_ge (fun late =>
            Nat.not_lt.mpr clear (above t l live late)),clear⟩
        exact .inl mem
      exact .inr (forward_mem hb cost (by omega) (labels t) (phase t l live)
        input (bound l) (by omega) (seg _ l below))
    contradiction

theorem front (hb : 43 ≤ C.job.b) (cost : C.job.a+1 ≤ 1)
    (test : scan C (C.job.b^3) 0 [] = true) (labels : Tags C p)
    (seg : ExactPortion C.job.b (C.job.a+1) lo hi x)
    (phase : PortionPhase C.job.b (C.job.a+1) lo hi x p)
    (order : lo ≤ hi) (entered : lo ≤ C.job.b^3) (entry : x lo ≤ UnitEval.floor C.job.b)
    (above : ∀ i, lo ≤ i → i ≤ hi → startCell C.job*C.job.b^2 ≤ i →
      UnitEval.floor C.job.b < x i)
    (high : C.job.b^5 < x hi) :
    C.job.b^3 ≤ hi ∧
      (x (C.job.b^3) ≤ UnitEval.start C.job.b ∨ x (C.job.b^3)=C.survivor) := by
  apply scan_sound hb cost test (Nat.zero_add _) labels seg phase order entered entry
    above high (Nat.zero_le _)
  intro l
  exact .inl (by rwa [show 0=lo by omega])

theorem trace_sound (hb : 43 ≤ b) (live : t ≤ hi) (stop : t+n ≤ b^5)
    (test : trace b c.toNat (-c).toNat n t (x t) = true)
    (seg : ExactPortion b c t hi x)
    (above : ∀ j, t ≤ j → j ≤ hi → UnitEval.floor b < x j)
    (high : b^5 < x hi) : False := by
  have base : 2 ≤ b := by omega
  induction n generalizing t with
  | zero =>
    rw [trace,decide_eq_true_eq] at test
    exact Nat.not_lt.mpr test (above _ (Nat.le_refl _) live)
  | succ n ih =>
    rw [trace,if_neg (Nat.not_le.mpr (above t (Nat.le_refl _) live))] at test
    split at test
    · rename_i small
      have lt : t < hi := by
        by_cases eq : t=hi
        · rw [eq] at small; omega
        omega
      have move := seg _ (Nat.le_refl _) lt
      unfold Chart.positive at move
      rw [sum5_eq base small,sum5_eq base (by omega : t < b^5),
        show x t+digits b (x t)+c.toNat-(digits b t+(-c).toNat) = x (t+1) by omega] at test
      exact ih lt (by omega) test (seg.restrict (by omega) (Nat.le_refl _))
        (fun j l u => above _ (by omega) u)
    contradiction

end Classification.General.SeedEval

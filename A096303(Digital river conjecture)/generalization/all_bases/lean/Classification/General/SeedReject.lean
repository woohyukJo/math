import Classification.General.SeedFinish

/-! The three arithmetic inputs establish the exact order-seven
inequality at the selected phase. No phase-independent loss is needed. -/
namespace Classification.General.SeedEval

open UnitTurn UnitEval Matched

variable {C : Case} {p : Int}

structure Ready (C : Case) (p : Int) : Prop where
  base : 43 ≤ C.job.b
  price : C.job.a+1 ≤ 1
  tags : Tags C p
  suffix : ∀ k ≤ C.job.b, upper C.job C.pick k = true → Late C.job.b (C.job.a+1) p k
  more : upper C.job (C.job.b^6+C.pick) C.job.b = true →
    Late C.job.b (C.job.a+1) ((2:Int)^(C.job.b^6)*p) C.job.b

theorem reject (ready : Ready C p) (verified : begins C = true)
    (extra : Long.tail C = true) (long : Long.passed = true) :
    Reject C.job.b (C.job.a+1) p 7 (UnitPrice.cap C.job.b 7) := by
  intro lo hi x order stop init seg phase below
  let b := C.job.b
  let J := C.job
  have hb : 43 ≤ b := ready.base
  have size : x lo ≤ floor C.job.b := init
  have wide : 4*b^6 < b^7 := by
    rw [Nat.pow_succ' (n:=6)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  suffices h : x hi ≤ 2*b^6 by
    change x hi < b^7 ∧ (hi = b^7 → 2*x hi ≤ b^7)
    exact ⟨by omega,by omega⟩
  apply Nat.le_of_not_gt
  intro bad
  have high : C.job.b^5 < x hi := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 5 ≤ 6)) (by omega)
  simp only [begins] at verified
  split at verified
  · exact Nat.not_lt.mpr (Nat.le_of_lt high)
      (ready.suffix 0 (Nat.zero_le _) verified (by simp) order (.inl size) seg phase)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at verified
  obtain ⟨⟨⟨⟨⟨short,_⟩,u⟩,v⟩,scan⟩,after⟩ := verified
  let S := startCell J*b^2
  have early : S ≤ b^3 := by
    unfold S
    rw [Nat.pow_succ' (n:=2)]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt short)
  have above (t) (l : lo ≤ t) (h : t ≤ hi) (e : S ≤ t) : floor C.job.b < x t := by
    apply Nat.lt_of_not_ge
    intro small
    have low := ready.suffix _ (Nat.le_of_lt short) u e h (.inl small)
      (seg.restrict l (Nat.le_refl _)) (phase.restrict l (Nat.le_refl _))
    omega
  have enter : lo ≤ b^3 := by
    by_cases yes : S ≤ lo
    · exact (Nat.not_lt.mpr size (above lo (Nat.le_refl _) order yes)).elim
    omega
  obtain ⟨live,small|out⟩ := front ready.base ready.price scan ready.tags
      seg phase order enter size above high
  · have eq : b*b^2 = b^3 := (Nat.pow_succ' (n:=2)).symm
    have low := ready.suffix b (Nat.le_refl _) v (Nat.le_of_eq eq) live
      (.inr ⟨eq.symm,small⟩) (seg.restrict enter (Nat.le_refl _))
      (phase.restrict enter (Nat.le_refl _))
    omega
  by_cases special : C.job.b = 127
  · rw [Long.tail,if_pos special,Bool.and_eq_true,decide_eq_true_eq] at extra
    have state := out.trans extra.1.1
    have h := long_end long special extra.1.2 live stop
      ⟨seg.restrict enter (Nat.le_refl _),fun _ l h => below _ (Nat.le_trans enter l) h⟩
      (phase.restrict enter (Nat.le_refl _)) state (ready.more extra.2)
    exact Nat.not_le_of_gt bad h
  rw [if_neg special,← out] at after
  have len := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 5)
  exact trace_sound ready.base live (by change b^3+(b^5-b^3) ≤ b^5; omega) after
    (seg.restrict enter (Nat.le_refl _))
    (fun t l h => above t (Nat.le_trans enter l) h (Nat.le_trans early l)) high

end Classification.General.SeedEval

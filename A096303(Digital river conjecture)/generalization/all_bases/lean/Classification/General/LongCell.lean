import Classification.General.SeedLong

/-! Soundness of one translated cell in the base-127 calculation.
Q is the length of the cell. Time has high part q, while space
can have high part q-1, q or q+1. -/
namespace Classification.General.SeedEval.Long
open PeakWord

variable {q z i n hi dst : Nat} {x : Nat → Nat} {l r : Int}

theorem four (h : z ≤ Q+1) : sum4 127 z = digits 127 z :=
  sum4_eq (by decide) (Nat.lt_of_le_of_lt h (by decide : Q+1 < 127^4))

theorem splitDigit (k : Nat) (h : z < Q) :
    digits 127 (k*Q+z) = digits 127 k + sum4 127 z := by
  rw [four (by omega)]
  exact digits_prefix (by decide) k 3 z h

theorem delta (qlo : 1 ≤ q) (qhi : q ≤ Q) (bound : z < 3*Q)
    (left : l = (sum4 127 (q-1) : Int)-sum4 127 q)
    (right : r = (sum4 127 (q+1) : Int)-sum4 127 q) :
    (digits 127 ((q-1)*Q+z) : Int)-digits 127 q = adj l r z := by
  rw [four (by omega : q-1 ≤ Q+1),four (by omega : q ≤ Q+1)] at left
  rw [four (by omega : q+1 ≤ Q+1),four (by omega : q ≤ Q+1)] at right
  have more : (q-1)*Q+Q=q*Q := by rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  unfold adj
  split
  · rw [splitDigit _ (by assumption)]; omega
  split
  · rw [show (q-1)*Q+z=q*Q+(z-Q) by omega,splitDigit _ (by omega)]
    omega
  rw [show (q-1)*Q+z=(q+1)*Q+(z-2*Q) by rw [Nat.succ_mul]; omega,splitDigit _ (by omega)]
  omega

theorem cell_exact (qlo : 1 ≤ q) (qhi : q ≤ Q)
    (left : l = (sum4 127 (q-1) : Int)-sum4 127 q)
    (right : r = (sum4 127 (q+1) : Int)-sum4 127 q)
    (size : i+n = Q) (fit : dst < 3*Q) (ok : cell l r n i z = dst)
    (live : q*Q+i ≤ hi) (seg : ExactPortion 127 (-2) (q*Q+i) hi x)
    (init : x (q*Q+i) = (q-1)*Q+z) (bad : 2*127^6 < x hi) :
    q*Q+Q ≤ hi ∧ x (q*Q+Q) = (q-1)*Q+dst := by
  induction n generalizing i z with
  | zero =>
    rw [Nat.add_zero] at size
    subst i
    rw [cell] at ok
    exact ⟨live,by rwa [← ok]⟩
  | succ n ih =>
    rw [cell] at ok
    split at ok
    · rename_i h
      have span : q*Q+i < hi := by
        by_cases eq : q*Q+i = hi
        · have le := Nat.mul_le_mul_right Q (by omega : q-1 ≤ Q)
          have space : Q*Q+3*Q < 2*127^6 := by decide
          rw [eq] at init
          omega
        omega
      have step := seg _ (Nat.le_refl _) span
      rw [Chart.positive,init,splitDigit q (by omega)] at step
      have head := delta qlo qhi h.1 left right
      have next : x (q*Q+(i+1)) = (q-1)*Q+(update l r i z).toNat := by
        rw [← Nat.add_assoc]
        unfold update at *
        omega
      exact ih (by omega : i+1+n=Q) ok (by omega)
        (seg.restrict (by omega) (Nat.le_refl _)) next
    omega

theorem track_exact (tests : links.all valid = true) (first : 1 ≤ q)
    (len : q+n=Q+1) (pos : 0 < n) (ok : track n q z = true)
    (live : q*Q ≤ hi) (seg : ExactPortion 127 (-2) (q*Q) hi x)
    (init : x (q*Q) = (q-1)*Q+z) (bad : 2*127^6 < x hi) :
    127^6+Q ≤ hi ∧ x (127^6+Q) ≤ 127^6+UnitEval.floor 127 := by
  induction n generalizing q z with
  | zero => omega
  | succ n ih =>
    rw [track] at ok
    cases found : links.find? (applies q z) with
    | none => simp [found] at ok
    | some L =>
      have member := List.mem_of_find?_eq_some found
      have h := List.find?_some found
      simp only [applies,Bool.and_eq_true,beq_iff_eq] at h
      have good := List.all_eq_true.mp tests _ member
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
      obtain ⟨span,next⟩ := cell_exact (i:=0) (n:=Q) (z:=L.src) (x:=x) (dst:=L.dst)
        first (by omega) h.1.2 h.2 (Nat.zero_add Q)
        good.1 good.2 (by rwa [Nat.add_zero]) (by rw [Nat.add_zero]; exact seg)
        (by rw [Nat.add_zero,h.1.1]; exact init) bad
      simp only [found] at ok
      by_cases last : n = 0
      · rw [if_pos last,decide_eq_true_eq] at ok
        have eq : q=Q := by omega
        have sum : (q-1)*Q+Q=q*Q := by
          rw [← Nat.succ_mul,show (q-1).succ=q by omega]
        have full : q*Q = 127^6 := by rw [eq]; rfl
        rw [full] at next span sum
        exact ⟨span,by omega⟩
      rw [if_neg last] at ok
      split at ok
      · rw [← Nat.succ_mul,Nat.succ_eq_add_one] at span next
        have more : (q-1)*Q+Q=q*Q := by
          rw [← Nat.succ_mul,show (q-1).succ=q by omega]
        exact ih (by omega) (by omega) (by omega) ok span
          (seg.restrict (Nat.mul_le_mul_right Q (Nat.le_succ q)) (Nat.le_refl _))
          (by rw [next,Nat.add_sub_cancel]; omega)
      exact (Bool.false_ne_true ok).elim

theorem long (test : passed = true) (live : Q ≤ hi)
    (seg : ExactPortion 127 (-2) Q hi x) (init : x Q = 2030022)
    (bad : 2*127^6 < x hi) :
    127^6+Q ≤ hi ∧ x (127^6+Q) ≤ 127^6+UnitEval.floor 127 := by
  obtain ⟨keys,walk⟩ := Bool.and_eq_true_iff.mp test
  exact track_exact keys (Nat.le_refl 1) (by decide : 1+Q=Q+1)
    (by decide) walk (by rwa [Nat.one_mul]) (by rw [Nat.one_mul]; exact seg)
    (by simpa only [Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.zero_add] using init) bad

end Classification.General.SeedEval.Long

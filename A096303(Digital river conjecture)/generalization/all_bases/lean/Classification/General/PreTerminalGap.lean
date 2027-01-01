import Classification.General.PreTerminalShift

/-! After a substantial deficit at a simple cut, every fresh
crossing enters late in the translated clock. The argument needs
only a bound up to the first possible attainment of the full target. -/
namespace Classification.General.PreTerminal.Stage
open Matched Projection

variable {b k L U q lo hi m : Nat} {d g p : Int} {allow : Int → Prop} {x : Nat → Nat}
variable (h : Stage b g d allow L U k)
include h

private theorem delayed (path : BeforeTop b g (b^(k+2)) lo hi x)
    (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (start : q*b^k ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ b^(k+1))
    (span : hi-q*b^k ≤ b^(m+1))
    (behind : x lo + gap b U k < q*b^(k+1)) :
    10*x hi ≤ 10*(q*b^(k+1)) + 3*b*b^(m+1) := by
  by_cases crossing : q*b^(k+1) ≤ x hi
  · obtain ⟨i,l,u,snap,above⟩ := path.excess_start h.hb (Nat.le_refl _) ord
      (Nat.le_refl _) (by omega : x lo ≤ q*b^(k+1)+b*(k+2)) h.jump crossing
    have wait : U*(b*(k+2)+1)^2 ≤ i-q*b^k := by
      apply Nat.le_of_not_gt
      intro early
      have big := h.large
      have price := h.price
      have move := CutGap.jump path h.hb (by omega) (Nat.le_refl _) l u
      have fit : (i-lo)*(b*(k+2)) ≤ gap b U k := by
        rw [gap,CutGap.gap,Nat.pow_succ,← Nat.mul_assoc U]
        exact Nat.mul_le_mul (by omega) (by omega)
      have := above i (Nat.le_refl _) u
      omega
    have time := Nat.le_trans start l
    have moved := shift h.hb (path.portion.restrict l (Nat.le_refl _))
      time stop above (fun t a c => path.below t (by omega) c)
    have norm := tag h.hb (phase.restrict l (Nat.le_refl _)) time u above
    have late : U*(drop (q*b^k) (q*b^(k+1)) x (i-q*b^k)+1) ≤ i-q*b^k := by
      rw [drop_eval x _ time]
      apply Nat.le_trans _ wait
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (by omega : x i-q*b^(k+1)+1 ≤ b*(k+2)+1) (by
        rw [Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have := h.late late (by omega) span moved (h.phase ok q) norm
    rw [drop_eval x _ (Nat.le_trans time u)] at this
    omega
  omega

/-- An a priori estimate below the full target is self-enforcing.
Use the same estimate at a proposed first crossing. -/
theorem deficit (path : ExactPortion b g lo hi x)
    (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (ord : lo ≤ hi) (first : q*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (span : hi-q*b^k ≤ b^(m+1))
    (fits : 10*(q*b^(k+1)) + 3*b*b^(m+1) < 10*b^(k+2))
    (behind : x (max lo (q*b^k)) + gap b U k < q*b^(k+1)) :
    10*x hi ≤ 10*(q*b^(k+1)) + 3*b*b^(m+1) := by
  let i := max lo (q*b^k)
  have l : lo ≤ i := Nat.le_max_left _ _
  have u : i ≤ hi := by unfold i; omega
  change x i + _ < _ at behind
  have estimate (j : Nat) (lj : i ≤ j) (uj : j ≤ hi)
      (before : ∀ t, i ≤ t → t < j → x t < b^(k+2)) :=
    h.delayed ⟨path.restrict l uj,before⟩ ok (phase.restrict l uj)
      (Nat.le_max_right _ _) lj (Nat.le_trans uj stop) (by omega : j-q*b^k ≤ b^(m+1)) behind
  apply estimate hi u (Nat.le_refl _)
  intro t lt ht
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,ls,us,high,below⟩ := WidePrice.crossing lt (by omega) hit
  have := estimate s (by omega) (by omega) below
  omega

theorem lowCase (path : ExactPortion b g lo hi x)
    (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (ord : lo ≤ hi) (first : 2*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (behind : x (max lo (2*b^k)) + gap b U k < 2*b^(k+1)) :
    10*x hi ≤ (20+3*b)*b^(k+1) := by
  have fits : 10*(2*b^(k+1))+3*b*b^(k+1) < 10*b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1),← Nat.mul_assoc 10,← Nat.add_mul,← Nat.mul_assoc 10]
    exact Nat.mul_lt_mul_of_pos_right (by have := h.base; omega) (Nat.pow_pos (by have := h.hb; omega))
  have := h.deficit path ok phase ord first stop (by omega : hi-2*b^k ≤ b^(k+1)) fits behind
  rw [Nat.add_mul]
  omega

theorem penultimate (path : ExactPortion b g lo hi x)
    (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (ord : lo ≤ hi) (first : (b-1)*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (near : b^(k+2) ≤ x hi + gap b U (k+2)) :
    (b-1)*b^(k+1) ≤ x (max lo ((b-1)*b^k)) + gap b U k := by
  apply Nat.le_of_not_gt
  intro behind
  have hb := h.hb
  have hk := h.large
  have size := h.small
  have full : b^(k+2) = (b-1)*b^(k+1)+b^(k+1) := by
    rw [Nat.pow_succ' (n:=k+1),← Nat.succ_mul,show (b-1).succ=b by omega]
  have span : hi-(b-1)*b^k ≤ b^(k-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [Nat.pow_succ'] at stop
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have cost : 3*b*b^(k-1+1) = 3*b^(k+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.pow_succ',Nat.mul_assoc]
  have := h.deficit path ok phase ord first stop span (by omega) behind
  omega

end Classification.General.PreTerminal.Stage

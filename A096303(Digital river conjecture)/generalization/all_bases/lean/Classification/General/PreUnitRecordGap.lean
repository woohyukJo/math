import Classification.General.PreUnitRecordCell

/-! At a cut missed by more than the cubic allowance, the last
crossing is delayed. Over one remaining cell it can recover only
sixteen subcells. The same argument excludes a line witness without
a record at its second simple cut. -/
namespace Classification.General.PreUnitRecord.Stage
open PreTerminal

variable {b k L U q n lo hi : Nat} {a p : Int} {allow : Int → Prop} {x : Nat → Nat}
variable (h : Stage b a allow L U k)
include h

theorem deficit (path : BeforeTop b a (b^(k+1)) lo hi x)
    (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (ord : lo ≤ hi) (first : q*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (span : hi-q*b^k ≤ b^(n+1))
    (behind : x (max lo (q*b^k)) + gap b U k < q*b^k) :
    x hi ≤ q*b^k+16*b^n := by
  have large := h.large
  have price := h.price
  have limit := CutGap.below_pace (q:=q) (h:=k+1) h.hb (by omega)
    (by omega : a.toNat ≤ k+1) h.late h.rot path ok tag ord stop span first
    (by
      have le : CutGap.gap b U (k+1) ≤ gap b U k := CutGap.gap_mono b U (by omega)
      rw [Nat.add_sub_cancel]
      omega)
  simpa only [Nat.add_sub_cancel,Nat.zero_mul,Nat.add_zero] using limit

theorem penultimate (path : BeforeTop b a (b^(k+1)) lo hi x)
    (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (ord : lo ≤ hi) (first : (b-1)*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (near : b^(k+1) ≤ x hi+gap b U (k+2)) :
    (b-1)*b^k ≤ x (max lo ((b-1)*b^k))+gap b U k := by
  apply Nat.le_of_not_gt
  intro behind
  have full : (b-1)*b^k+b^k=b^(k+1) := Projection.width h.hb k
  have span : hi-(b-1)*b^k ≤ b^(k-1+1) := by rw [Nat.sub_add_cancel h.unit]; omega
  have := h.deficit path ok tag ord first stop span behind
  have := h.small
  have := h.part
  omega

theorem lowCase (path : ExactPortion b a lo hi x)
    (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (start : lo ≤ 2*b^k) (first : 2*b^k ≤ hi) (stop : hi ≤ b^(k+1))
    (behind : x (2*b^k)+gap b U k < 2*b^k) : x hi ≤ 18*b^k := by
  let s := 2*b^k
  have fits : 18*b^k < b^(k+1) := by
    have := h.base
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have estimate (t : Nat) (l : s ≤ t) (u : t ≤ hi)
      (under : ∀ j, s ≤ j → j < t → x j < b^(k+1)) : x t ≤ 18*b^k := by
    have lim := h.deficit (q:=2) (n:=k)
      ⟨path.restrict start u,under⟩ ok (tag.restrict start u) l l
      (by omega) (by omega) (by rw [Nat.max_self]; exact behind)
    omega
  apply estimate hi first (Nat.le_refl _)
  intro t lt ht
  apply Nat.lt_of_not_ge
  intro high
  have init : x s < b^(k+1) := by unfold s; omega
  obtain ⟨u,l,r,big,under⟩ := WidePrice.crossing lt init high
  have := estimate u (by omega) (by omega) under
  omega

end Classification.General.PreUnitRecord.Stage

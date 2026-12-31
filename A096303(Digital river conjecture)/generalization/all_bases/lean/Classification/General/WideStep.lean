import Classification.General.WideHalf

/-!
A path entering [T,bT] at height at most 2T/b stays below 2T.
The first phase ends at 2T in time. In the remaining phase, adding
(b-2)T to space turns a first crossing of 2T into a first hit of bT.
-/
namespace Classification.General.WidePrice

open Matched CutGap

variable {b k lo hi U L K : Nat} {a p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem no_late_cross (hb : 3 ≤ b)
    (last : DigitBand.Excludes b (a-↑(b-2 : Nat)) allow 2 b (b-1) K (k+1))
    (seg : BeforeTop b a (2*b^(k+1)) lo hi x) (ok : allow p)
    (phase : PortionPhase b a lo hi x p)
    (start : 2*b^(k+1) ≤ lo) (order : lo < hi) (stop : hi ≤ b^(k+2))
    (init : x lo ≤ b^(k+1)+K*(k+2)) : x hi < 2*b^(k+1) := by
  let Y := (b-2)*b^(k+1)
  have full : Y+2*b^(k+1) = b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    unfold Y
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ b)]
  have cap : Y+b^(k+1) = (b-1)*b^(k+1) := by
    unfold Y
    rw [← Nat.succ_mul,show (b-2).succ = b-1 by omega]
  have safe (t : Nat) (lt : lo ≤ t) (ut : t < hi) : Y+x t < b^(k+2) := by
    have := seg.below _ lt ut
    omega
  obtain ⟨path,tag⟩ := add_head (k:=k+1) (by omega : 2 ≤ b)
    seg.portion phase safe (b-2) rfl (by omega)
  apply Nat.lt_of_not_ge
  intro hit
  have moved : PortionHit b (a-↑(b-2 : Nat)) (b^(k+2)) lo hi (fun t => Y+x t)
      (b^(k+2)-hi) (Y+x hi-b^(k+2)) :=
    ⟨order,path,safe,by omega,by omega⟩
  apply last moved ok tag start (by rwa [← Nat.pow_succ'])
  change Y+x lo ≤ (b-1)*b^(k+1)+K*(k+2)
  omega

def Step (b : Nat) (a : Int) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
    b^(k+1) ≤ lo → lo ≤ hi → hi ≤ b^(k+2) → x lo ≤ 2*b^k → x hi < 2*b^(k+1)

theorem step (hb : 3 ≤ b) (large : a.toNat ≤ k+2)
    (cuts : Cuts b a allow (L*(b+1)) k)
    (rot : Rotates (b^k) allow) (wait : Delay b (a-1) allow U L)
    (enough : U*(b*(k+2)+1)^2 ≤ b^k)
    (small : L*(b*(k+2)+1) < b^(k+1)) : Step b a allow k := by
  intro lo hi x p seg ok phase start order stop init
  apply Nat.lt_of_not_ge
  intro hit
  have next := double_lt hb k
  obtain ⟨s,ls,sh,high,under⟩ := crossing order (by omega : x lo < 2*b^(k+1)) hit
  have first (t : Nat) (l : lo ≤ t) (u : t ≤ s) (stop' : t ≤ 2*b^(k+1)) :
      x t ≤ b^(k+1)+L*(b*(k+2)+1) := by
    have seg' : BeforeTop b a (2*b^(k+1)) lo t x :=
      ⟨seg.restrict (Nat.le_refl _) (by omega),fun j l' u' => under j l' (by omega)⟩
    exact first_half hb large cuts.first rot wait enough seg' ok
      (phase.restrict (Nat.le_refl _) (by omega)) start l stop' init
  have late : 2*b^(k+1) < s := by
    apply Nat.lt_of_not_ge
    intro le
    have := first s (by omega) (Nat.le_refl _) le
    omega
  let l := max lo (2*b^(k+1))
  have low : lo ≤ l := Nat.le_max_left _ _
  have start' : 2*b^(k+1) ≤ l := Nat.le_max_right _ _
  have len : l < s := by unfold l; omega
  have left : x l ≤ b^(k+1)+L*(b+1)*(k+2) := by
    by_cases le : 2*b^(k+1) ≤ lo
    · rw [show l = lo from Nat.max_eq_left le]
      omega
    have h := first l low (by omega) (by unfold l; omega)
    rw [Nat.mul_assoc,Nat.succ_mul]
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have top : BeforeTop b a (2*b^(k+1)) l s x :=
    ⟨seg.restrict low sh,fun t lt ut => under _ (by omega) ut⟩
  exact Nat.not_lt.mpr high (no_late_cross hb cuts.last top ok
    (phase.restrict low sh) start' len (by omega) left)

theorem steps (hb : 3 ≤ b) (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b (a-1) K allow) (cap : a-1 ≤ ↑(b-1 : Nat))
    (tests : ∀ M, ∃ H, ∀ k ≥ H, Cuts b a allow M k) :
    ∃ N, ∀ k ≥ N, Step b a allow k := by
  obtain ⟨U,L,wait⟩ := delay (by omega) peak rot cap
  obtain ⟨H,cuts⟩ := tests (L*(b+1))
  obtain ⟨J,space⟩ := eventually_space (by omega : 2 ≤ b) U L
  refine ⟨H+J+a.toNat+8,?_⟩
  intro k hk
  apply step hb (by omega) (cuts k (by omega)) (rot k (by omega)) wait
  · have first := space (k+1) (by omega)
    unfold Space at first
    rw [Nat.add_sub_cancel] at first
    have up : (b*(k+2)+1)^2 ≤ (b*(k+1+2)+1)^3 :=
      Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3))
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))) _)
    unfold gap at first
    exact Nat.le_trans (Nat.mul_le_mul_left U up) (by omega)
  · have next := space (k+2) (by omega)
    unfold Space at next
    rw [show k+2-1 = k+1 by omega] at next
    omega

end Classification.General.WidePrice

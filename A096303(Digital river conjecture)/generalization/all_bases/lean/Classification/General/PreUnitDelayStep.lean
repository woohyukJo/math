import Classification.General.PreUnitDelayCell

/-!
After time 2T remove 2T from the clock and T from space on the
last nonnegative excess. The resulting comparison has price a-1
and length at most (b-2)T, so the narrow terminal estimate applies.
-/
namespace Classification.General.PreUnitDelay
open Matched WidePrice DigitBand

variable {b k m w lo hi L : Nat} {a d p : Int} {allow : Int → Prop}
  {x : Nat → Nat}

def budget (b L : Nat) := (L+1)*(b+1)

def Narrow (b m L : Nat) (a : Int) (allow : Int → Prop) (k : Nat) :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    lo ≤ hi → hi ≤ (b-1)*b^(k+1) → x lo ≤ budget b L*(k+2) →
    ExactPortion b (a-1) lo hi x → allow p → PortionPhase b (a-1) lo hi x p →
      x hi < m*b^(k+1)

def Step (b m w : Nat) (a : Int) (allow : Int → Prop) (k : Nat) :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    b^(k+1) ≤ lo → lo ≤ hi → hi ≤ b^(k+2) → x lo ≤ w*b^k →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi < (m+1)*b^(k+1)

theorem allowance (b L k : Nat) :
    b*(k+2) ≤ budget b L*(k+2) ∧ L*(b*(k+2)+1) ≤ budget b L*(k+2) := by
  unfold budget
  rw [Nat.mul_assoc,Nat.succ_mul b,Nat.succ_mul L]
  have le := Nat.mul_le_mul_left L (by omega : b*(k+2)+1 ≤ b*(k+2)+(k+2))
  omega

theorem rest (hb : 3 ≤ b) (hm : 1 ≤ m) (large : a.toNat ≤ k+2)
    (rot : Rotates (b^(k+1)) allow) (narrow : Narrow b m L a allow k)
    (seg : BeforeTop b a (b^(k+2)) lo hi x) (ok : allow p)
    (phase : PortionPhase b a lo hi x p)
    (start : 2*b^(k+1) ≤ lo) (order : lo ≤ hi) (stop : hi ≤ b^(k+2))
    (init : x lo ≤ b^(k+1)+budget b L*(k+2)) : x hi < (m+1)*b^(k+1) := by
  have base : 2 ≤ b := by omega
  have low := Nat.le_mul_of_pos_left (b^(k+1)) hm
  rw [Nat.succ_mul]
  by_cases hit : b^(k+1) ≤ x hi
  · obtain ⟨i,l,u,bound,above⟩ := seg.excess_start base (Nat.le_refl _) order
      (Nat.le_refl hi) init (Nat.le_trans (jump base large) (allowance b L k).1) hit
    have cut : BeforeTop b a (b^(k+2)) i hi x :=
      ⟨seg.portion.restrict l (Nat.le_refl _),fun t lt ht => seg.below t (by omega) ht⟩
    have after := Nat.le_trans start l
    obtain ⟨path,tag⟩ := excess base (by omega : 2 < b) cut (phase.restrict l (Nat.le_refl _))
      after u stop above
    rw [show a+1-↑(2:Nat)=a-1 by omega] at path tag
    have limit : hi-2*b^(k+1) ≤ (b-1)*b^(k+1) := by
      rw [Nat.sub_mul,Nat.one_mul,← Nat.pow_succ',show (k+1).succ=k+2 by omega]
      omega
    have small : drop (2*b^(k+1)) (b^(k+1)) x (i-2*b^(k+1)) ≤ budget b L*(k+2) := by
      rw [drop_eval _ _ after]
      omega
    have est := narrow (Nat.sub_le_sub_right u _) limit small path
      (rot _ (Nat.dvd_mul_left _ _) p ok) tag
    rw [drop_eval _ _ (Nat.le_trans start order)] at est
    omega
  omega

theorem step (hb : 3 ≤ b) (hm : 1 ≤ m) (small : m+1 ≤ b) (hw : w < b)
    (cheap : a-w ≤ d-1) (large : a.toNat ≤ k+2)
    (first : Excludes b (a-1) allow 0 w w 0 k) (narrow : Narrow b m L a allow k)
    (rot : Rotates (b^k) allow) (peak : LinearPeak b d L allow)
    (room : L*(b*(k+2)+1) < b^(k+1)) : Step b m w a allow k := by
  intro lo hi x p start order stop init seg ok phase
  have low : x lo < b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.lt_of_le_of_lt init (Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos (by omega)))
  have fit : (m+1)*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ small
  have reserve : 2*b^(k+1) ≤ (m+1)*b^(k+1) := Nat.mul_le_mul_right _ (by omega)
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,ls,sh,high,under⟩ := crossing order (by omega : x lo < (m+1)*b^(k+1)) hit
  have piece (u v : Nat) (l : lo ≤ u) (h : v ≤ s) : BeforeTop b a (b^(k+2)) u v x :=
    ⟨seg.restrict l (by omega),fun t lt ut =>
      Nat.lt_of_lt_of_le (under t (by omega) (by omega)) fit⟩
  have front (t : Nat) (l : lo ≤ t) (u : t ≤ s) (endtime : t ≤ 2*b^(k+1)) :
      x t ≤ b^(k+1)+L*(b*(k+2)+1) :=
    half (by omega) hw cheap large first rot peak (piece _ _ (Nat.le_refl _) u) ok
      (phase.restrict (Nat.le_refl _) (by omega)) start l endtime init
  have later : 2*b^(k+1) < s := by
    apply Nat.lt_of_not_ge
    intro early
    have := front s (by omega) (Nat.le_refl _) early
    omega
  let i := max lo (2*b^(k+1))
  have left : lo ≤ i := Nat.le_max_left _ _
  have cut : 2*b^(k+1) ≤ i := Nat.le_max_right _ _
  have right : i ≤ s := by unfold i; omega
  have bound : x i ≤ b^(k+1)+budget b L*(k+2) := by
    by_cases late : 2*b^(k+1) ≤ lo
    · rw [show i=lo from Nat.max_eq_left late]
      omega
    have first := front i left right (by unfold i; omega)
    have := (allowance b L k).2
    omega
  have rotate : Rotates (b^(k+1)) allow :=
    fun j div => rot j (Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ _)) div)
  exact Nat.not_lt.mpr high (rest hb hm large rotate narrow (piece _ _ left (Nat.le_refl _))
    ok (phase.restrict left sh) cut right (by omega) bound)

end Classification.General.PreUnitDelay

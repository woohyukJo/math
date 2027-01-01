import Classification.General.PreUnitDelay
import Classification.General.PreTagList
import Classification.General.ReversePivot

/-! Constants for the ordinary records at the first unit price.
The common cap and the linear delay estimate use no further tables.
A reverse estimate with relative error 1/2 is enough for translation. -/
namespace Classification.General.PreUnitRecord
open PreTerminal Matched Physical.Pre OrderedCharge.Batch

variable {b k L U w i lo hi : Nat} {a p : Int} {allow : Int → Prop}
  {r : Obstruction.Row} {D : Requests.Data} {x : Nat → Nat}

def floor (b L U k : Nat) := b^k + (gap b U (k+2) + entry b L (k+1))

structure Stage (b : Nat) (a : Int) (allow : Int → Prop) (L U k : Nat) : Prop where
  base : 128 ≤ b
  large : b ≤ k
  price : a ≤ ↑b
  rot : Rotates (b^k) allow
  late : CutGap.Pace b a allow U 0 16
  small : 4*(gap b U (k+2) + entry b L (k+1)) < b^(k-1)
  back : Reverse.Bounded b (-a) (floor b L U k) (2*b^k)
  single : ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    lo ≤ hi → hi ≤ b^k → x lo ≤ b^(k-1) → ExactPortion b a lo hi x →
    allow p → PortionPhase b a lo hi x p → x hi ≤ b^k + entry b L k

theorem eventual_space (hb : 2 ≤ b) (L U : Nat) :
    ∃ N, ∀ k ≥ N, 4*(gap b U (k+2) + entry b L (k+1)) < b^(k-1) := by
  obtain ⟨J,room⟩ := CutGap.eventually_space hb ((b^2*4)*(U+(L+1))) 0
  refine ⟨J+1,?_⟩
  intro k large
  have bound := room (k+2) (by omega)
  let y := b*(k+2+2)+1
  have linear : b*(k+1+2)+1 ≤ y^3 := by
    have hy : b*(k+1+2)+1 ≤ y := Nat.succ_le_succ (Nat.mul_le_mul_left b (by omega))
    have hp := Nat.pow_le_pow_right (show 0 < y from Nat.succ_pos _) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at hp
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=b^2)
  have cap : b^2*4*(U+(L+1))*y^3 < b^(k+1) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  rw [Nat.mul_assoc (b^2*4),Nat.add_mul] at cap
  rw [← Nat.pow_add,show 2+(k-1)=k+1 by omega,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left (L+1) linear) (U*y^3))) cap

theorem stages (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ L U N, ∀ k ≥ N, Stage r.b (unitAt r D i) (Group r i) L U k := by
  have base : 2 ≤ r.b := by omega
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  have high := Int.le_trans (unit_spec cov hi).2.1 (SiteTiming.cap_le cov hi)
  have top : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
  obtain ⟨U,late⟩ := PreUnitDelay.delayed mem hb peaks prices hi
  obtain ⟨L,J,single⟩ := PreUnitDelay.cap mem hb peaks prices hi (Int.le_refl _) 0
  obtain ⟨B,size⟩ := eventual_space base L U
  obtain ⟨T,back⟩ := Reverse.relative_bound base (-(unitAt r D i)) (by decide : 0 < 2)
  obtain ⟨wide,thin⟩ := PreUnitDelay.bounds mem hb hi
  refine ⟨L,U,r.b+J+B+T+1,?_⟩
  intro k large
  have room := size k (by omega)
  refine ⟨hb,by omega,by omega,rotates_group hr (by omega) _,?_,room,?_,?_⟩
  · intro p n F lo last x l u stop init path ok phase
    have limit := late.pace l u stop init path ok phase
    exact Nat.le_trans limit (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  · have enough := pow_grows base k
    have := Nat.pow_le_pow_right (by omega : 0 < r.b) (Nat.sub_le k 1)
    apply Reverse.Bounded.weaken (back (floor r.b L U k) (by unfold floor; omega))
      (Int.le_refl _) (Nat.le_refl _)
    unfold floor
    omega
  intro lo last x p order stop init seg ok phase
  have test := single (k-1) (by omega) (lo:=lo) (hi:=last) (x:=x) (p:=p)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),show k-1+2=k+1 by omega] at test
  have start := Nat.le_trans init
    (Nat.le_mul_of_pos_left _ (by unfold PreUnitDelay.width; omega : 0 < PreUnitDelay.width D))
  have le := test order stop (Nat.le_trans start (Nat.le_add_right _ _)) seg ok phase
  have extra : k+1 ≤ r.b*(k+2)+1 := by
    have := Nat.le_mul_of_pos_left (k+2) (by omega : 0 < r.b)
    omega
  exact Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ L) extra) _)

namespace Stage
variable (h : Stage b a allow L U k)
include h

theorem hb : 2 ≤ b := Nat.le_trans (by decide) h.base

theorem unit : 1 ≤ k := by have := h.base; have := h.large; omega

theorem jump : (b-1)*(k+1)+a.toNat ≤ b*(k+1) := by
  have := Nat.succ_mul (b-1) (k+1)
  rw [show (b-1).succ=b by have := h.base; omega] at this
  have := h.large
  have := h.price
  omega

theorem short : entry b L k ≤ b^(k-1) := by
  have := h.small
  have := entry_mono b L (show k ≤ k+1 by omega)
  omega

theorem tiny : 4*(gap b U (k+2) + entry b L (k+1)) < b^k :=
  Nat.lt_of_lt_of_le h.small (Nat.pow_le_pow_right (by have := h.hb; omega) (Nat.sub_le k 1))

theorem phase (ok : allow p) (q : Nat) : allow ((2:Int)^(q*b^k)*p) :=
  h.rot _ (Nat.dvd_mul_left _ _) _ ok

end Stage
end Classification.General.PreUnitRecord

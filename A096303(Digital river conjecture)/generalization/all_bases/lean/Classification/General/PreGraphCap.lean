import Classification.General.PreGraphImage

/-! A cap for every partial cell at either of two adjacent prices. The initial time can be arbitrary and only the input positions are bounded by the full chart. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

def width (b : Nat) := (3*b+9)/10

structure Layer (b h g L : Nat) (allow : Int → Prop) : Prop where
  base : 128≤b
  long : 8≤h
  rot : Rotates (b^h) allow
  keep : PreUnitLift.Retain b 0 4 (h+1)
  small : 20*PreTerminal.entry b L h≤b^(h+1)
  fee : (b-1)*(h+2)+(g+1)≤PreTerminal.entry b L h
  lower : ∃ A, Cap b g A allow L (h-1)

namespace Layer
variable (w : Layer b h g L allow)
include w

theorem size : PreTerminal.entry b L h≤width b*b^h ∧
    b^(h+1)≤20*(width b*b^h) ∧ width b*b^h≤b^(h+1) := by
  have := w.base
  have l := Nat.mul_le_mul_right (b^h) (by unfold width;omega : b≤20*width b)
  have u := Nat.mul_le_mul_right (b^h) (by unfold width;omega : width b≤b)
  rw [Nat.mul_assoc 20,← Nat.pow_succ',Nat.succ_eq_add_one] at l
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at u
  have := w.small
  omega

theorem local_cap (fee : r≤1) (path : ExactPortion b (g+r:Nat) lo hi x)
    (ok : allow p) (phase : PortionPhase b (g+r:Nat) lo hi x p)
    (ord : lo≤hi) (stop : hi≤b^h) (start : x lo≤width b*b^h) :
    x hi≤b^(h+1)+PreTerminal.entry b L h := by
  obtain ⟨d,cap⟩ := w.lower
  have := w.long
  have init : r*b^h+x lo≤PreFast.width b*b^h := by
    have := Nat.mul_le_mul_right (b^h) (by unfold width PreFast.width;omega : r+width b≤PreFast.width b)
    rw [Nat.add_mul] at this;omega
  have upper := cap.linear fee path ok phase ord
    (by rw [Nat.sub_add_cancel (by omega : 1≤h)];exact init)
    (by rwa [Nat.sub_add_cancel (by omega : 1≤h)])
  rw [show h-1+2=h+1 by omega,show h-1+3=h+2 by omega] at upper
  rw [PreTerminal.entry,Nat.succ_mul];omega

theorem one (fee : r≤1) (digit : q<b)
    (path : ExactPortion b (g+r:Nat) lo hi x)
    (ok : allow p) (phase : PortionPhase b (g+r:Nat) lo hi x p)
    (above : q*b^h≤lo) (ord : lo≤hi) (stop : hi≤(q+1)*b^h)
    (start : x lo≤q*b^(h+1)+width b*b^h)
    (under : ∀ t, lo≤t → t<hi → x t<b^(h+2)) :
    x hi≤(q+1)*b^(h+1)+PreTerminal.entry b L h := by
  have := w.base
  have hb : 2≤b := by omega
  have limit : q*b^(h+1)≤b^(h+2) := by
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have last : hi≤b^(h+1) := by
    rw [Nat.pow_succ'];exact Nat.le_trans stop (Nat.mul_le_mul_right _ digit)
  by_cases high : q*b^(h+1)≤x hi
  · obtain ⟨i,l,u,snap,live⟩ := UnitTurn.last_entry ord start (fun j lj hj small => by
      have z := path.growth hb lj hj (Nat.lt_of_lt_of_le small limit)
      rw [Int.toNat_ofNat] at z
      have := w.fee;have := w.size;omega) high
    have left := Nat.le_trans above l
    have moved := PreTerminal.shift hb (path.restrict l (Nat.le_refl _))
      left last live (fun t lt ht => under t (by omega) ht)
    have norm := PreTerminal.tag hb (phase.restrict l (Nat.le_refl _)) left u live
    have val := w.local_cap fee moved (w.rot _ (Nat.dvd_mul_left _ _) p ok) norm
      (Nat.sub_le_sub_right u _) (by rw [Nat.succ_mul] at stop;omega)
      (by rw [drop_eval x _ left];omega)
    rw [drop_eval x _ (by omega : q*b^h≤hi)] at val
    rw [Nat.succ_mul];omega
  rw [Nat.succ_mul];omega
end Layer

end Classification.General.PreFast.FastGraph

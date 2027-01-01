import Classification.General.PreGraphWideTests

/-! A launch no higher than seven eighths of a spatial cell has excess at most the rounded three-tenths allowance at the first cut. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

theorem wide_start (hb : 128≤b) (upper : b≤256)
    (bound : Sync.Grid.Bounds b h g allow) (long : b*(h+3)≤b^(h+1))
    (fee : g≤b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (l : lo≤hi) (stop : hi≤b^(h+1)) (start : 8*x lo≤7*b^(h+2)) :
    x hi≤b^(h+2)+width b*b^(h+1) := by
  have base : 2≤b := by omega
  obtain ⟨one,two⟩ := tests hb upper
  have room : x lo≤allowance b*b^(h+1) := by
    have z := Nat.mul_le_mul_right (b^(h+1))
      (by unfold allowance;omega : 7*b≤8*allowance b)
    rw [Nat.mul_assoc 7,← Nat.pow_succ' (n:=h+1),show (h+1).succ=h+2 by rfl,Nat.mul_assoc 8] at z
    omega
  have early (i : Nat) (li : lo≤i) (ui : i≤hi) (near : i≤b/10*b^h) :
      x i < b^(h+2) := by
    have high := bound (by omega : 0≤b) one
      (by simp : 0*b^h≤lo) li near room (path.restrict (Nat.le_refl _) ui)
      ok (phase.restrict (Nat.le_refl _) ui)
    rwa [← Nat.pow_succ' (n:=h+1)] at high
  let P := b^(h+2)
  let E := width b*b^(h+1)
  have less : E<P := by
    unfold P E
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold width;omega) (Nat.pow_pos (by omega))
  have low : x lo≤P := by unfold P;omega
  apply Nat.le_of_not_gt
  intro bad
  change P+E<x hi at bad
  obtain ⟨i,l',r',hit,under⟩ := WidePrice.crossing l (by omega : x lo<P+E+1) bad
  obtain ⟨t,lt,last,snap,above⟩ := UnitTurn.last_entry (Nat.le_of_lt l')
    (by omega : x lo≤P+1*b^(h+1)) (fun j a b' c => by
      have high := path.growth base a (by omega) (show x j<b^(h+2) from c)
      rw [Int.toNat_ofNat] at high
      rw [Nat.mul_succ b (h+2)] at long
      have := Nat.mul_le_mul_right (h+2) (Nat.sub_le b 1)
      unfold P at *;omega) (by omega : P≤x i)
  have gate : b/10*b^h≤t := by
    apply Nat.le_of_not_gt
    intro e
    exact Nat.not_lt.mpr (above t (Nat.le_refl _) last)
      (early t lt (by omega) (Nat.le_of_lt e))
  have clock (j : Nat) (_ : t≤j) (_ : j<i) :
      digits b j=digits b 0+digits b (j-0) := by simp [digits_zero]
  obtain ⟨run,ph⟩ := WidePrice.strip base (path.restrict lt r') (phase.restrict lt r')
    (Nat.zero_le t) (Nat.zero_le i) above clock
    (fun j u v => digits_remove (k:=h+2) base (Nat.dvd_refl _)
      (above j u (Nat.le_of_lt v)) (by
        have := under j (by omega) v;change x j<P+P;omega))
  have price : coefficient b g 0 P=↑(g+1:Nat) := by
    rw [coefficient,show P=b^(h+2) by rfl,WidePrice.digit_one base,digits_zero];omega
  simp only [price,Nat.sub_zero,Int.pow_zero,Int.one_mul] at run ph
  have conclusion := bound (by omega : 1≤b) two gate last
    (by rw [← Nat.pow_succ',Nat.succ_eq_add_one];omega : i≤b*b^h)
    (x:=1) (f:=drop 0 P x) (by rw [drop,Nat.zero_add];omega) run ok ph
  rw [drop,Nat.zero_add] at conclusion
  unfold E at *;omega

end Classification.General.PreFast.FastGraph

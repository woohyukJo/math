import Classification.General.PreWrapHigh
import Classification.General.PreWrapDuration

/-! At every simple cut after the second, a small start either remains at moderate height or continues a stable record. The high estimate uses the actual number of completed cells. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def moderate (b : Nat) := 4+(3*b+9)/10

def Dichotomy (b h g : Nat) (allow : Int → Prop) :=
  ∀ {n lo : Nat} {x : Nat → Nat} {p : Int}, 2≤n → n≤b → lo≤n*b^h →
    20*x lo≤b^(h+1) → ExactPortion b g lo (n*b^h) x → allow p →
    PortionPhase b g lo (n*b^h) x p →
    10*x (n*b^h)≤(20+3*b)*b^(h+1) ∨ n*b^(h+1)≤x (n*b^h)+b^(h+1)

theorem saved (hb : 128≤b) (keep : PreUnitLift.Retain b 0 4 (h+1))
    (ord : lo≤t) (stop : t≤b^(h+1))
    (large : b^(h+1)≤Y) (bound : Y≤b*b^(h+1))
    (init : Y≤x lo+b^(h+1)/4)
    (run : ExactPortion b g lo t x) :
    Y≤x t+b^(h+1) := by
  let Z := Y-b^(h+1)/4
  have top : Z≤b^(h+1+1) := by
    rw [Nat.pow_succ']
    unfold Z;omega
  have le : b^(h+1)≤b^(h+1+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hold := (keep (A:=g) (lo:=lo) (hi:=t) (f:=fun i => (x i:Int))
    (by omega) top (by unfold Z;omega) ord (by omega)
    (by dsimp only; unfold Z; omega)
    (by intro i l r _; dsimp only;rw [Int.toNat_ofNat];exact run i l r)
    t ord (Nat.le_refl _)).2
  unfold Z at hold
  omega

open PreTerminal

theorem terminal (st : Stage b g A allow L U h)
    (stable : Stable b g allow L U h)
    (keep : PreUnitLift.Retain b 0 4 (h+1)) : Dichotomy b h g allow := by
  intro n lo x p low high ord small path ok phase
  have hb := st.base
  have two := Nat.mul_le_mul_right (b^h) low
  have stop : n*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ high
  by_cases behind : x (max lo (2*b^h))+gap b U h<2*b^(h+1)
  · exact .inl (st.lowCase path ok phase ord two stop behind)
  have start : lo≤2*b^h := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at behind
    have := st.smallGap
    omega
  rw [Nat.max_eq_right start] at behind
  obtain ⟨t,c,miss,e⟩ := first start (Nat.le_of_not_gt behind)
  have time := e.clock
  have limit : t≤n*b^h := by omega
  have present := st.project (q:=1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) limit) ok (phase.restrict (Nat.le_refl _) limit) small
    (c:=c) (Nat.le_trans miss (gap_mono b U (by omega : h≤h+1))) e
  obtain ⟨j,y,hj,hj',next,_,value⟩ := st.chain stable present (by decide : 2≤2)
    low high (path.restrict e.ord (Nat.le_refl _)) ⟨e.clock,e.value⟩ (Nat.le_refl _)
  have loss := Nat.le_trans next.1 (gap_mono b U (by omega : h+1≤h+2))
  have cost := st.small
  exact .inr (saved hb keep hj' stop (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.mul_le_mul_right _ high) (by omega)
    (path.restrict (Nat.le_trans e.ord hj) (Nat.le_refl _)))

end Classification.General.PreFast.Sync

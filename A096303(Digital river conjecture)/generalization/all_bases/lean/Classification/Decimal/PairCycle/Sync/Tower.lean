import Classification.Decimal.PairCycle.Sync.Boost
import Classification.Decimal.PairCycle.Sync.Roof

namespace Classification.Decimal.PairCycle.Sync

theorem secondRev : D.Rev 2 10100 (10^11) false :=
  boost (u:=5) (j:=8) (by decide) (by decide) (by decide)
    (by decide) (by decide) initialRev

/-- The first scale only has 1111 digits available. A sequence of
    average estimates raises the coefficient to eleven in 740 digits. -/
private theorem firstRoof : D.Rev 11 10100 (10^740) false := by
  have r3 : D.Rev 3 10100 (10^20) false :=
    boost (u:=11) (j:=17) (by decide) (by decide) (by decide)
      (by decide) (by decide) secondRev
  have r4 : D.Rev 4 10100 (10^34) false :=
    boost (u:=20) (j:=31) (by decide) (by decide) (by decide)
      (by decide) (by decide) r3
  have r5 : D.Rev 5 10100 (10^55) false :=
    boost (u:=34) (j:=52) (by decide) (by decide) (by decide)
      (by decide) (by decide) r4
  have r6 : D.Rev 6 10100 (10^88) false :=
    boost (u:=55) (j:=84) (by decide) (by decide) (by decide)
      (by decide) (by decide) r5
  have r7 : D.Rev 7 10100 (10^137) false :=
    boost (u:=88) (j:=133) (by decide) (by decide) (by decide)
      (by decide) (by decide) r6
  have r8 : D.Rev 8 10100 (10^211) false :=
    boost (u:=137) (j:=207) (by decide) (by decide) (by decide)
      (by decide) (by decide) r7
  have r9 : D.Rev 9 10100 (10^322) false :=
    boost (u:=211) (j:=318) (v:=322) (by decide) (by decide) (by decide)
      (by decide) (by decide) r8
  have r10 : D.Rev 10 10100 (10^489) false :=
    boost (u:=322) (j:=485) (v:=489) (by decide) (by decide) (by decide)
      (by decide) (by decide) r9
  have r11 : D.Rev 11 10100 (10^740) false :=
    boost (u:=489) (j:=735) (v:=740) (by decide) (by decide) (by decide)
      (by decide) (by decide) r10
  exact r11

private theorem firstSize {p q k : Nat} (eq : 9*k+1=10^p) (gap : q+2≤p) :
    2*(10^p+10^q)≤19*k := by
  have g : 10^(q+2)≤10^p := D.pow_mono gap
  have : 0<10^q := D.pow_pos _
  rw [Nat.pow_add] at g
  omega

/-- On subsequent scales each coefficient raise can simply spend
    four times the previous number of digits. -/
private theorem raises {H u : Nat} (hu : 21≤u) (base : D.Rev 0 H (10^u) false)
    (c : Nat) (hc : c≤19) : D.Rev c H (10^(4^c*u)) false := by
  induction c with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact base
  | succ c ih =>
    have floor : u≤4^c*u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Reverse.raise D (u:=4^c*u) (C:=c) (by omega) (by omega) (ih (by omega))

private theorem laterRoof {a : Nat} (ha : 10^100≤a) :
    ∃ W, D.Rev 19 (9*a+19) W false ∧ 2*W≤10^a := by
  let u := (a-1)/4^19
  have hu : 21≤u ∧ 4^19*u<a ∧ a≤4^19*(u+1) := by unfold u;omega
  have size : 12*(9*(a+3))≤10^u := by
    have g : 300*(u-14)+600<10^(u-14) := Reverse.growth D _ (by omega)
    have e : 10^u=10^(u-14)*10^14 := by
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 14≤u)]
    omega
  have small := (PairCycle.large (by omega : 14≤a+3)).1
  rw [Cap,if_neg (by omega : a+3≠2),if_neg (by omega : a+3≠3),
    if_neg (by omega : ¬a+3≤13),if_neg (by omega : ¬a+3≤111)] at small
  have base : D.Rev 0 (9*a+19) (10^u) false :=
    D.revMono small (by omega) (by omega) size
  exact ⟨_,raises hu.1 base 19 (by decide),Nat.le_of_lt (D.double hu.2.1)⟩

private theorem initialPivot {p q k : Nat} (eq : 9*k+1=10^p) (cap : 9*p+10≤10100)
    (roof : D.Rev 11 10100 (10^q) false) : D.Rev 10 (9*k+8) (10^p+10^q) false := by
  apply D.powPivot (C:=10) (L:=10100) p
  · change 9*k+8≤10^p+10100
    rw [← eq];omega
  · change ((9*p:Nat):Int)+10≤(10100:Nat);omega
  exact roof

theorem reverseTower {k : Nat} (shape : 9*k+1=10^1111 ∨ ∃ a≥10^100, k=10^a) :
    ∃ V, D.Rev 10 (9*k+8) V false ∧ 2*V≤19*k := by
  rcases shape with eq | ⟨a,ha,rfl⟩
  · exact ⟨_,initialPivot (p:=1111) (q:=740) eq (by decide) firstRoof,
      firstSize (p:=1111) (q:=740) eq (by decide)⟩
  obtain ⟨W,roof,size⟩ := laterRoof ha
  refine ⟨9*10^a+W,?_,by omega⟩
  apply D.pivotRev (C:=10) (P:=9*10^a) (L:=9*a+19) (by omega)
  · intro x hx
    have bound : D.s x≤9*(a+1) :=
      D.lowDigits (a+1) _ (by change x<10^(a+1);rw [Nat.pow_succ];omega)
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact roof

end Classification.Decimal.PairCycle.Sync

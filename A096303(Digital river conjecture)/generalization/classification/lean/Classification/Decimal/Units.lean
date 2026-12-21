import Classification.Decimal.Lag.Split
import Classification.Decimal.Early.Induction

namespace Classification.Decimal
open GateBound

theorem dip : FifthDip := by
  obtain ⟨L,b⟩ := Lag.splitAtQ
  refine ⟨L+100,?_⟩
  intro h hh u s
  obtain ⟨n,rfl⟩ : ∃ n, h=n+3 := ⟨h-3,by omega⟩
  have lt : Lag.Q n<10^(n+3) := by
    rw [Lag.eqQ];exact D.powStrict (by omega : n+2<n+3)
  obtain ⟨r,_,w,p⟩ := Clock.visit D s.setup lt
  have split := b n (by omega) s p
  rw [Lag.eqQ] at p
  rcases split with low|high
  · rw [Lag.eqQ] at low
    have pos : 0<10^(n+2) := D.pow_pos _
    refine ⟨10^(n+2),r,w,p,?_,?_,?_⟩
    all_goals rw [show n+3-1=n+2 by omega]
    · exact Nat.le_refl _
    · omega
    rw [show n+3-4=n-1 by omega];exact low
  apply Early.highDip (m:=n+1) (by omega) s (Early.jump (by omega)) p
  rw [show 10^(n+1+1)+10^(n+1)=Lag.J n by
    rw [Lag.J,Nat.pow_succ',Nat.pow_succ'];omega]
  exact high

theorem allMarks : ToMarks :=
  marksOfEntries (entryLaw (firstTwoOfWindow (windowOfDip dip)))

theorem allUnits (e : Nat) : OneLabel 10 e 9 decLabel 1 := units allMarks e

theorem fromThree {e : Nat} (other : OneLabel 10 e 9 decLabel 3) : ExactCycles 10 9 e :=
  fromDip dip other

end Classification.Decimal

namespace Classification

theorem decimalUnitIff {e x y : Nat} (hx : ¬3 ∣ x+e) :
    Meet 10 e x y ↔ ¬3 ∣ y+e := by
  constructor
  · intro h
    have g := decimalNecessary h
    rw [← decimalLabel,← decimalLabel,Decimal.unitLabelOf hx] at g
    have test : ∀ r : Fin 9, 1=decLabel r.val → r.val%3≠0 := by decide
    have w := test ⟨(y+e)%9,Nat.mod_lt _ (by decide)⟩ g
    change (y+e)%9%3≠0 at w
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at w
    omega
  intro hy
  exact Decimal.allUnits e x y (by unfold Permitted;omega) (by unfold Permitted;omega)
    (Decimal.unitLabelOf hx) (Decimal.unitLabelOf hy)

theorem decimalOne (x : Nat) : Meet 10 0 1 x ↔ ¬3 ∣ x :=
  decimalUnitIff (by decide)

end Classification

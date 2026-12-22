import Classification.Lag.Base
import Classification.Lag.Induction
import Classification.Lag.Small
import Classification.Lag.Bridge
import Classification.Lag.Route

namespace Classification.Octal.Lag

theorem range : ShortRange := by
  intro m lo hi
  by_cases large : 7≤m
  · have g := middle (by omega : 2≤m-5) (by omega)
    rw [Nat.sub_add_cancel (by omega : 5≤m)] at g
    exact g
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 by omega) with rfl|rfl|rfl|rfl
  · exact three
  · exact four
  · exact five
  · exact six

theorem lag {m : Nat} (hm : 3≤m) : Timing.Lag m :=
  all (fun _ _ _ small tag path avoid => base small tag path avoid) range hm

theorem law : Timing.LagLaw := ⟨3,fun _ h => lag h⟩

end Classification.Octal.Lag

namespace Classification.Octal
open GateBound

theorem secondSide : SideOne := sideOne (fifthLaw (Timing.gapLaw Lag.law))

theorem secondMarks : ToMarks second 1 := by
  have quiet := quietOne secondSide
  have entry := firstTwoOfQuiet (.inr ⟨rfl,rfl⟩) quiet
  have tasks := withBurst (withRestart (.inr rfl) (withDelay (.inr rfl) entry))
  have early := entryLaw (.inr ⟨rfl,rfl⟩) tasks
  have upper := tasksOfLaws (.inr ⟨rfl,rfl⟩) (Cost.delay (.inr rfl)) early
  exact toMarks (.inr ⟨rfl,rfl⟩) (boundsOfUpper (.inr ⟨rfl,rfl⟩) upper)

theorem fromThird (three : SideThree) (e : Nat) : ExactCycles 8 7 e :=
  fromSides secondSide three e

end Classification.Octal

namespace Classification

/-- All three phases 1, 2 and 4 lie in one meeting class at every drift. -/
theorem octalOne (e : Nat) : OneLabel 8 e 7 octLabel 1 :=
  Gate.fromChains Octal.O table8 (by decide) (by decide)
    (Octal.blocksFromMarks (.inr rfl) Octal.secondMarks e)

theorem octalOneIff {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y)
    (label : (x+e)%7=1 ∨ (x+e)%7=2 ∨ (x+e)%7=4) :
    Meet 8 e x y ↔ ((y+e)%7=1 ∨ (y+e)%7=2 ∨ (y+e)%7=4) := by
  have l : octLabel ((x+e)%7)=1 := by unfold octLabel;split <;> first | omega | (split <;> omega)
  constructor
  · intro meet
    have r := l.symm.trans (octalNecessary meet)
    unfold octLabel at r
    split at r <;> first | omega | (split at r <;> omega)
  intro r
  apply octalOne e x y hx hy l
  unfold octLabel
  split <;> first | omega | (split <;> omega)

end Classification

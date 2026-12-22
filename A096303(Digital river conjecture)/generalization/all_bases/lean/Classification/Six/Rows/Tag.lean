import Classification.Six.Rows.Advance
import Classification.Six.Rows.Walk

namespace Classification.Six.Rows
open Clock

variable {h c p a i j x y : Nat} {f : Nat → Nat} {w : Int}

def Label (p a : Nat) := (a=1 ∧ (p=1 ∨ p=4)) ∨ (a=2 ∧ (p=2 ∨ p=3))

theorem Stamp.tagged (g : Stamp c p i w) (label : Label p a) (pos : 0≤w) :
    Tagged a c 0 i w.toNat := by
  have code : ((36-i%36)%4=0 ∧ i%2=0) ∨ ((36-i%36)%4=1 ∧ i%2=1) ∨
      ((36-i%36)%4=2 ∧ i%2=0) ∨ ((36-i%36)%4=3 ∧ i%2=1) := by omega
  unfold Stamp One.code at g
  unfold Tagged phase side
  rcases code with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩|⟨e,t⟩ <;>
    rw [e] at g <;> simp only [t,if_true,if_neg (by decide : ¬1=0)] <;>
    rcases label with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp at g <;> omega

theorem Stamp.mark (g : Stamp c 1 i x) : One.Mark c i x := by
  have size : One.code (36-i%36)<5 := by unfold One.code;split <;> decide
  rw [Stamp,Nat.one_mul,Nat.mod_eq_of_lt size] at g
  unfold One.Mark phase;omega

theorem posStart (_s : Sort.Scale h f) (co : c≤4) (time : i≤6^h)
    (top : x<6^h) (tag : phase c 0 i x=p*One.code (36-i%36)%5) :
    State h f c p i x := by
  refine ⟨co,time,by omega,by omega,by intro;omega,?_⟩
  unfold Stamp
  rw [← tag]
  unfold phase;omega

theorem stateStep (s : Sort.Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (small : trial R h c i w<((6^h:Nat):Int)) :
    State h f c p (i+1) (trial R h c i w) ∧ Walk h c i w (i+1) (trial R h c i w) :=
  ⟨advance s g lt small,move s g lt⟩

end Classification.Six.Rows

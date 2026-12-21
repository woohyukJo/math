import Classification.Decimal.Cell.Account
import Classification.Decimal.Track
namespace Classification.Decimal.Cell
open Envelope

/-- b is the effective coefficient for the whole 100-word, biased by 35. -/
def Match (c A i b : Nat) := 35+c+D.s A=D.s (i/100)+b ∧ b<104

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (c A i x U p : Nat) :=
  goal*U≤p ∨
  (35+c+D.s A<D.s (i/100) ∧ fee x*U≤p) ∨
  D.s (i/100)+104≤35+c+D.s A ∨
  ∃ b u, Match c A i b ∧ u*U≤p ∧ Account b (100-i%100) x u

variable {c A b i x U p : Nat}

theorem alignedIndex (time : i%100=0) (g : Match c A i b) :
    (x+b+phase c 0 i (10000*A+x))%9=0 := by
  have h := g.1
  have := residue A
  have := residue (i/100)
  unfold phase;omega

theorem restartWord (data : DataOK) (hx : x<10000) (time : i%100=0)
    (tag : Tagged c 0 i (10000*A+x)) (creditPaid : fee x*U≤p) :
    Live c A i x U p := by
  by_cases paid : goal≤fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 35+c+D.s A<D.s (i/100)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : D.s (i/100)+104≤35+c+D.s A
  · exact .inr (.inr (.inl high))
  let b := 35+c+D.s A-D.s (i/100)
  have g : Match c A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (Envelope.phases tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<10000)
    (tag : Tagged c 0 (i+1) (10000*A+x))
    (matchB : Match c A i b) {u : Nat} (limit : u*U≤p)
    (current : Account b (99-i%100) x u) :
    Live c A (i+1) x U p := by
  by_cases last : i%100=99
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match c A (i+1) b := by
    unfold Match;rw [show (i+1)/100=i/100 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 100-(i+1)%100=99-i%100 by omega]
  exact current

theorem costIndex (g : Match c A i b) :
    index b (99-i%100)<122 ∧ D.s A+c+53=D.s i+index b (99-i%100) := by
  have f : D.s i=D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  have l : D.s (99-i%100)+D.s (i%100)=18 := D.complement 2 _ (by change _<100;omega)
  rw [Ascend.digit (x:=99-i%100) (by omega),Ascend.sum] at l
  unfold Match at g
  unfold index;omega

end Classification.Decimal.Cell

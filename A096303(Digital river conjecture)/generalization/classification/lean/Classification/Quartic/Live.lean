import Classification.Quartic.Account
namespace Classification.Octal.Quartic
open Envelope

/-- b is the effective coefficient for the whole 64-word, biased by 27. -/
def Match (A i b : Nat) := 31+O.s A=O.s (i/64)+b ∧ b<128

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (A i x U p : Nat) :=
  goal*U≤p ∨
  (31+O.s A<O.s (i/64) ∧ fee x*U≤p) ∨
  O.s (i/64)+128≤31+O.s A ∨
  ∃ b u, Match A i b ∧ u*U≤p ∧ Account b (64-i%64) x u

variable {A b i x U p : Nat}

theorem members (tag : Tagged 2 4 0 i x) : phase 4 0 i x∈[1,2,4] := by
  unfold Tagged octLabel at tag
  simp only [show ¬(2:Nat)=1 by decide,if_false] at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  split at tag <;> first | omega | (split at tag <;> omega)

theorem alignedIndex (time : i%64=0) (g : Match A i b) :
    (x+b+phase 4 0 i (4096*A+x))%7=0 := by
  have h := g.1
  have := residue A
  have := residue (i/64)
  unfold phase;omega

theorem restartWord (data : DataOK) (hx : x<4096) (time : i%64=0)
    (tag : Tagged 2 4 0 i (4096*A+x)) (creditPaid : fee x*U≤p) :
    Live A i x U p := by
  by_cases paid : goal≤fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 31+O.s A<O.s (i/64)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : O.s (i/64)+128≤31+O.s A
  · exact .inr (.inr (.inl high))
  let b := 31+O.s A-O.s (i/64)
  have g : Match A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (members tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<4096)
    (tag : Tagged 2 4 0 (i+1) (4096*A+x))
    (matchB : Match A i b) {u : Nat} (limit : u*U≤p)
    (current : Account b (63-i%64) x u) :
    Live A (i+1) x U p := by
  by_cases last : i%64=63
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match A (i+1) b := by
    unfold Match;rw [show (i+1)/64=i/64 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 64-(i+1)%64=63-i%64 by omega]
  exact current

theorem costIndex (g : Match A i b) :
    Cell.index b (63-i%64)<142 ∧ O.s A+(45)=O.s i+Cell.index b (63-i%64) := by
  have f : O.s i=O.s (i/64)+O.s (i%64) := O.splitDigit i 2
  have l : O.s (63-i%64)+O.s (i%64)=14 := O.complement 2 _ (by change _<64;omega)
  rw [Ascend.digit (x:=63-i%64) (by omega),Ascend.sum] at l
  unfold Match at g
  unfold Cell.index;omega

end Classification.Octal.Quartic

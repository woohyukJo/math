import Classification.Cubic.Account
namespace Classification.Octal.Cubic
open Envelope

/-- b is the effective coefficient for the whole 512-word, biased by 27. -/
def Match (A i b : Nat) := 30+O.s A=O.s (i/512)+b ∧ b<94

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (A i x U p : Nat) :=
  goal*U≤p ∨
  (30+O.s A<O.s (i/512) ∧ fee x*U≤p) ∨
  O.s (i/512)+94≤30+O.s A ∨
  ∃ b u, Match A i b ∧ u*U≤p ∧ Account b (512-i%512) x u

variable {A b i x U p : Nat}

theorem members (tag : Tagged 1 3 0 i x) : phase 3 0 i x∈[3,5,6] := by
  have : phase 3 0 i x<7 := Nat.mod_lt _ (by decide)
  unfold Tagged octLabel at tag
  simp only [if_true] at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  split at tag <;> first | omega | (split at tag <;> omega)

theorem alignedIndex (time : i%512=0) (g : Match A i b) :
    (x+b+phase 3 0 i (4096*A+x))%7=0 := by
  have h := g.1
  have := residue A
  have := residue (i/512)
  unfold phase;omega

theorem restartWord (data : DataOK) (hx : x<4096) (time : i%512=0)
    (tag : Tagged 1 3 0 i (4096*A+x)) (creditPaid : fee x*U≤p) :
    Live A i x U p := by
  by_cases paid : goal≤fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 30+O.s A<O.s (i/512)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : O.s (i/512)+94≤30+O.s A
  · exact .inr (.inr (.inl high))
  let b := 30+O.s A-O.s (i/512)
  have g : Match A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (members tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<4096)
    (tag : Tagged 1 3 0 (i+1) (4096*A+x))
    (matchB : Match A i b) {u : Nat} (limit : u*U≤p)
    (current : Account b (511-i%512) x u) :
    Live A (i+1) x U p := by
  by_cases last : i%512=511
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match A (i+1) b := by
    unfold Match;rw [show (i+1)/512=i/512 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 512-(i+1)%512=511-i%512 by omega]
  exact current

theorem costIndex (g : Match A i b) :
    index b (511-i%512)<115 ∧ O.s A+51=O.s i+index b (511-i%512) := by
  have f : O.s i=O.s (i/512)+O.s (i%512) := O.splitDigit i 3
  have l : O.s (511-i%512)+O.s (i%512)=21 := O.complement 3 _ (by change _<512;omega)
  rw [digEq (511-i%512) (by omega),dig] at l
  unfold Match at g
  unfold index;omega

end Classification.Octal.Cubic

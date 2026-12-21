import Classification.OctalCellRate
namespace Classification.Octal.Cell
open Envelope

/-- b is the effective coefficient for the whole 64-word, biased by 27. -/
def Match (a A i b : Nat) := a+28+O.s A=O.s (i/64)+b ∧ b<74

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (a A i x U p : Nat) :=
  goal*U≤p ∨
  (a+28+O.s A<O.s (i/64) ∧ fee a x*U≤p) ∨
  O.s (i/64)+74≤a+28+O.s A ∨
  ∃ b u, Match a A i b ∧ u*U≤p ∧ Account a b (64-i%64) x u

variable {a A b i x U p : Nat}

theorem smallStart (data : DataOK a) (hx : x≤88) : Live a A i x U p := by
  by_cases low : a+28+O.s A<O.s (i/64)
  · exact .inr (.inl ⟨low,by rw [freeEntry data.base hx,Nat.zero_mul];omega⟩)
  by_cases high : O.s (i/64)+74≤a+28+O.s A
  · exact .inr (.inr (.inl high))
  let b := a+28+O.s A-O.s (i/64)
  exact .inr (.inr (.inr ⟨b,0,⟨by unfold b;omega,by unfold b;omega⟩,by rw [Nat.zero_mul];omega,
    starting data (by omega) (by unfold b;omega) hx⟩))

theorem members (tag : Tagged a (a+1) 0 i x) : phase (a+1) 0 i x∈phases a := by
  have lo : phase (a+1) 0 i x<7 := Nat.mod_lt _ (by decide)
  unfold Tagged octLabel at tag
  unfold phases
  by_cases e : a=1
  · rw [if_pos e] at tag ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at tag <;> first | omega | (split at tag <;> omega)
  rw [if_neg e] at tag ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  split at tag <;> first | omega | (split at tag <;> omega)

theorem alignedIndex (time : i%64=0) (g : Match a A i b) :
    (x+b+phase (a+1) 0 i (4096*A+x))%7=0 := by
  have h := g.1
  have := residue A
  have := residue (i/64)
  unfold phase;omega

theorem restartWord (data : DataOK a) (hx : x<4096) (time : i%64=0)
    (tag : Tagged a (a+1) 0 i (4096*A+x)) (creditPaid : fee a x*U≤p) :
    Live a A i x U p := by
  by_cases paid : goal≤fee a x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : a+28+O.s A<O.s (i/64)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : O.s (i/64)+74≤a+28+O.s A
  · exact .inr (.inr (.inl high))
  let b := a+28+O.s A-O.s (i/64)
  have g : Match a A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee a x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact full data g.2 hx (members tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK a) (hx : x<4096)
    (tag : Tagged a (a+1) 0 (i+1) (4096*A+x))
    (matchB : Match a A i b) {u : Nat} (limit : u*U≤p)
    (current : Account a b (63-i%64) x u) :
    Live a A (i+1) x U p := by
  by_cases last : i%64=63
  · rw [last,Nat.sub_self] at current
    rcases finish data.base current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match a A (i+1) b := by
    unfold Match;rw [show (i+1)/64=i/64 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 64-(i+1)%64=63-i%64 by omega]
  exact current

theorem costIndex (g : Match a A i b) :
    index b (63-i%64)<88 ∧ O.s A+(a+42)=O.s i+index b (63-i%64) := by
  have f : O.s i=O.s (i/64)+O.s (i%64) := O.splitDigit i 2
  have l : O.s (63-i%64)+O.s (i%64)=14 := O.complement 2 _ (by change _<64;omega)
  rw [Ascend.digit (x:=63-i%64) (by omega),Ascend.sum] at l
  unfold Match at g
  unfold index;omega

end Classification.Octal.Cell

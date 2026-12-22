import Classification.Seven.Cell.Account
import Classification.Seven.Track
namespace Classification.Seven.Cell

/-- b is the effective coefficient for the whole 49-word, biased by 35. -/
def Match (c A i b : Nat) := 35+c+R.s A=R.s (i/49)+b ∧ b<92

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (c A i x U p : Nat) :=
  goal*U≤p ∨
  (35+c+R.s A<R.s (i/49) ∧ fee x*U≤p) ∨
  R.s (i/49)+92≤35+c+R.s A ∨
  ∃ b u, Match c A i b ∧ u*U≤p ∧ Account b (49-i%49) x u

variable {c A b i x U p : Nat}

theorem alignedIndex (time : i%49=0) (g : Match c A i b) :
    (x+b+phase c 0 i (2401*A+x))%6=0 := by
  have h := g.1
  have := residue A
  have := residue (i/49)
  unfold phase;omega

theorem phaseMem {n x : Nat} (tag : Tagged c 0 i x) :
    phase c 0 i x∈phases n := by
  simpa only [Tagged,phases,List.mem_cons,List.not_mem_nil,or_false] using tag

theorem restartWord (data : DataOK) (hx : x<2401) (time : i%49=0)
    (tag : Tagged c 0 i (2401*A+x)) (creditPaid : fee x*U≤p) :
    Live c A i x U p := by
  by_cases paid : goal≤fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 35+c+R.s A<R.s (i/49)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : R.s (i/49)+92≤35+c+R.s A
  · exact .inr (.inr (.inl high))
  let b := 35+c+R.s A-R.s (i/49)
  have g : Match c A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (phaseMem tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<2401)
    (tag : Tagged c 0 (i+1) (2401*A+x))
    (matchB : Match c A i b) {u : Nat} (limit : u*U≤p)
    (current : Account b (48-i%49) x u) :
    Live c A (i+1) x U p := by
  by_cases last : i%49=48
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match c A (i+1) b := by
    unfold Match;rw [show (i+1)/49=i/49 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 49-(i+1)%49=48-i%49 by omega]
  exact current

theorem costIndex (g : Match c A i b) :
    index b (48-i%49)<104 ∧ R.s A+c+47=R.s i+index b (48-i%49) := by
  have f : R.s i=R.s (i/49)+R.s (i%49) := R.splitDigit i 2
  have l : R.s (48-i%49)+R.s (i%49)=12 := R.complement 2 _ (by change _<49;omega)
  have d (z : Nat) (lt : z<49) : R.s z=z/7+z%7 := by
    have e : R.s z=R.s (z/7)+z%7 := R.s_div z
    rw [e,R.small (z/7) (by change z/7<7;omega)]
  rw [d (48-i%49) (by omega)] at l
  unfold Match at g
  unfold index;omega

end Classification.Seven.Cell

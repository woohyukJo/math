import Classification.Six.Cell.Account
import Classification.Six.Track
namespace Classification.Six.Cell

/-- b is the effective coefficient for the whole 36-word, biased by 35. -/
def Match (c A i b : Nat) := 35+c+R.s A=R.s (i/36)+b ∧ b<69

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (c A i x U p : Nat) :=
  goal*U≤p ∨
  (35+c+R.s A<R.s (i/36) ∧ fee x*U≤p) ∨
  R.s (i/36)+69≤35+c+R.s A ∨
  ∃ b u, Match c A i b ∧ u*U≤p ∧ Account b (36-i%36) x u

variable {c A b i x U p : Nat}

theorem alignedIndex (time : i%36=0) (g : Match c A i b) :
    (x+b+phase c 0 i (1296*A+x)+4)%5=0 := by
  have h := g.1
  have := residue A
  have := residue (i/36)
  unfold phase;omega

/-- A full 36-step interval has even length. At a partial entry,
    the remaining length has the parity of the start clock. -/
theorem phaseMem {n x : Nat} (tag : Tagged 2 c 0 i x) (parity : i%2=n%2) :
    phase c 0 i x∈phases n := by
  have t := tag.2
  unfold side at t
  unfold phases
  rw [parity] at t
  split at t <;> split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem restartWord (data : DataOK) (hx : x<1296) (time : i%36=0)
    (tag : Tagged 2 c 0 i (1296*A+x)) (creditPaid : fee x*U≤p) :
    Live c A i x U p := by
  by_cases paid : goal≤fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 35+c+R.s A<R.s (i/36)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : R.s (i/36)+69≤35+c+R.s A
  · exact .inr (.inr (.inl high))
  let b := 35+c+R.s A-R.s (i/36)
  have g : Match c A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (phaseMem tag (by omega)) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<1296)
    (tag : Tagged 2 c 0 (i+1) (1296*A+x))
    (matchB : Match c A i b) {u : Nat} (limit : u*U≤p)
    (current : Account b (35-i%36) x u) :
    Live c A (i+1) x U p := by
  by_cases last : i%36=35
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match c A (i+1) b := by
    unfold Match;rw [show (i+1)/36=i/36 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 36-(i+1)%36=35-i%36 by omega]
  exact current

theorem costIndex (g : Match c A i b) :
    index b (35-i%36)<79 ∧ R.s A+c+45=R.s i+index b (35-i%36) := by
  have f : R.s i=R.s (i/36)+R.s (i%36) := R.splitDigit i 2
  have l : R.s (35-i%36)+R.s (i%36)=10 := R.complement 2 _ (by change _<36;omega)
  have d (z : Nat) (lt : z<36) : R.s z=z/6+z%6 := by
    have e : R.s z=R.s (z/6)+z%6 := R.s_div z
    rw [e,R.small (z/6) (by change z/6<6;omega)]
  rw [d (35-i%36) (by omega)] at l
  unfold Match at g
  unfold index;omega

end Classification.Six.Cell

import Classification.General.PreObservePrice

/-! On the two-digit time grid a clock cell contributes at most
T². On the one-digit position grid each missing cell costs at least
11T/12. After multiplying the grids by their common refinement,
the factor L cancels. -/
namespace Classification.General.PreObserve
open Mass

variable {b u v w : Nat}

def time (b u v : Nat) := cumulative (z b) b 2 v-cumulative (z b) b 2 u
def gain (b w : Nat) := G b*(G b-before (z b) b w)

theorem clock (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) :
    time b u v ≤ (v-u)*(T b)^2 := by
  have base : 2 ≤ b := by omega
  have le : u ≤ b^2 := by omega
  have eq := sumLevels_split (levelMass (z b) b 2) u (v-u)
  rw [Nat.add_sub_of_le (Nat.le_of_lt ord),levelMass_cumulative base (valid hb) cap,
    levelMass_cumulative base (valid hb) le] at eq
  rw [time,eq,Nat.add_sub_cancel_left,← sumLevels_const]
  apply sumLevels_le
  intro i hi
  exact levelMass_le base (valid hb) (by omega)

theorem strict (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : 12*(v-u) < 11*(b-w)) : G b*time b u v < T b*gain b w := by
  have hz := valid hb
  have tp : 0 < T b := Nat.pow_pos hz.qpos
  have gp : 0 < G b := geom_pos hz (by omega)
  have tail := tail_cost hb fit
  have mass : (v-u)*T b < G b-before (z b) b w := by
    have weighted := Nat.mul_lt_mul_of_pos_right gap tp
    rw [Nat.mul_assoc,Nat.mul_assoc 11] at weighted
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le weighted tail)
  calc
    _ ≤ G b*((v-u)*T b^2) := Nat.mul_le_mul_left _ (clock hb ord cap)
    _ = G b*T b*((v-u)*T b) := by rw [Nat.pow_two]; ac_rfl
    _ < G b*T b*(G b-before (z b) b w) := Nat.mul_lt_mul_of_pos_left mass (Nat.mul_pos gp tp)
    _ = _ := by unfold gain; ac_rfl

theorem cutoff (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : 12*(v-u) < 11*(b-w)) :
    ∃ P Q, 0 < P ∧ G b*Q < T b*P ∧ P*time b u v < Q*gain b w := by
  have h := strict hb ord cap fit gap
  have pos : 0 < G b := geom_pos (valid hb) (by omega)
  refine ⟨G b+gain b w,T b+time b u v,by omega,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_add (T b),Nat.mul_comm (G b) (T b)]
    omega
  rw [Nat.add_mul,Nat.add_mul (T b),Nat.mul_comm (gain b w) (time b u v)]
  omega

end Classification.General.PreObserve

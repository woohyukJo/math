import Classification.General.ExitInputs

/-!
The two lists in a signed word use different phase spacings. Verify
their lengths, the bounds on every offset and each congruence in (2)
of GeneratedCycles. The checks concern the endpoints of the proposed
cells, independently of the estimates along the paths joining them.
-/
namespace Classification.General.ExitEval

def Job.clearance (J : Job) := J.h*(J.b-1)+J.b/3
def Job.allowance (J : Job) := J.e*J.b^2
def Job.delay (J : Job) := J.j*J.b
def Job.initial (J : Job) (k : Nat) := J.entry[k/J.groups]?.getD 0

def Job.shape (J : Job) :=
  decide (11 ≤ J.b ∧ J.b ≤ 127 ∧ 0 < J.ell ∧ J.ell < J.b ∧
    J.groups = Nat.gcd J.ell (J.b^4) ∧ J.stride = Nat.gcd J.ell (J.b^3) ∧
    J.g < J.groups ∧ 0 < J.stride ∧ J.stride ∣ J.groups ∧
    J.entry.length*J.groups = J.ell ∧ J.middle.length*J.stride = J.ell ∧
    -(↑(J.b/4 : Nat) : Int) ≤ J.a ∧ J.a ≤ 2 ∧
    4 ≤ J.h ∧ J.h ≤ 16 ∧ 1 ≤ J.e ∧ J.e ≤ 3 ∧ 1 ≤ J.j ∧ J.j ≤ 2 ∧
    J.clearance + J.allowance < J.b^3 ∧ J.delay < J.b^3 ∧
    (J.b < 22 → -1 ≤ J.a ∧ J.h = 4 ∧ J.e = 1 ∧ J.j = 1))

def Job.aligned (J : Job) (k : Nat) (y : Int) :=
  (y+J.a-1)%↑(J.b-1) = (↑(2^k*J.x : Nat) : Int)%↑(J.b-1)

def Job.checkOffsets (J : Job) (k : Nat) :=
  decide (k%J.groups ≠ J.g ∨
    (k/J.groups < J.entry.length ∧
    (↑(J.b^4 : Nat) : Int) - ↑(J.b^5 : Nat) < J.initial k ∧
    J.initial k ≤ -↑J.clearance ∧
    (J.initial k+J.a-1)%↑(J.b-1) = (↑(2^k*J.x : Nat) : Int)%↑(J.b-1))) &&
  decide (k%J.stride ≠ J.g%J.stride ∨
    (k/J.stride < J.middle.length ∧
    -(↑(J.b^3 : Nat) : Int) ≤ J.offset k ∧ J.offset k ≤ ↑J.allowance ∧
    (J.offset k+J.a-1)%↑(J.b-1) = (↑(2^k*J.x : Nat) : Int)%↑(J.b-1)))

def Job.layout (J : Job) := J.shape && (List.range J.ell).all J.checkOffsets

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem layouts : roster.all Job.layout = true := by
  simp only [roster,List.all_append,Bool.and_eq_true]
  all_goals repeat (apply And.intro)
  all_goals decide +kernel

set_option maxRecDepth 8000 in
theorem offset_counts :
    (roster.map (fun J => J.entry.length)).sum = 5185 ∧
    (roster.map (fun J => J.middle.length)).sum = 5281 ∧
    (roster.filter (fun J => J.groups != J.stride)).length = 32 := by
  decide +kernel

variable {J : Job} {k : Nat}

theorem shape_ok (mem : J ∈ roster) : J.shape = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp layouts J mem)).1

theorem offsets_ok (mem : J ∈ roster) (lt : k < J.ell) : J.checkOffsets k = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp layouts J mem)).2 k
    (List.mem_range.mpr lt)

theorem initial_bounds (mem : J ∈ roster) (lt : k < J.ell) (start : k%J.groups=J.g) :
    k/J.groups < J.entry.length ∧
    (↑(J.b^4 : Nat) : Int) - ↑(J.b^5 : Nat) < J.initial k ∧
    J.initial k ≤ -↑J.clearance ∧ J.aligned k (J.initial k) :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (offsets_ok mem lt)).1).resolve_left
    (fun ne => ne start)

theorem middle_bounds (mem : J ∈ roster) (lt : k < J.ell)
    (idx : k%J.stride=J.g%J.stride) :
    k/J.stride < J.middle.length ∧
    -(↑(J.b^3 : Nat) : Int) ≤ J.offset k ∧ J.offset k ≤ ↑J.allowance ∧
    J.aligned k (J.offset k) :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (offsets_ok mem lt)).2).resolve_left
    (fun ne => ne idx)

/-- The middle-cell class is invariant under the three-digit
clock step, including the reduction modulo the full period. -/
theorem middle_next (mem : J ∈ roster) (k : Nat) :
    ((k+J.b^3)%J.ell)%J.stride = k%J.stride := by
  have shape := of_decide_eq_true (shape_ok mem)
  have stride := shape.2.2.2.2.2.1
  have left : J.stride ∣ J.ell := stride.symm ▸ Nat.gcd_dvd_left _ _
  have right : J.stride ∣ J.b^3 := stride.symm ▸ Nat.gcd_dvd_right _ _
  rw [Nat.mod_mod_of_dvd _ left,← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd right,Nat.add_zero]

/-- A terminal phase selects a valid middle entry even when the
middle list is longer than the list of initial offsets. -/
theorem terminal_index (mem : J ∈ roster) (lt : k < J.ell)
    (last : (k+J.b^3)%J.groups=J.g) :
    k/J.stride < J.middle.length ∧ J.aligned k (J.offset k) := by
  have shape := of_decide_eq_true (shape_ok mem)
  have stride := shape.2.2.2.2.2.1
  have div := shape.2.2.2.2.2.2.2.2.1
  have right : J.stride ∣ J.b^3 := stride.symm ▸ Nat.gcd_dvd_right _ _
  have idx := congrArg (fun p => p%J.stride) last
  dsimp only at idx
  rw [Nat.mod_mod_of_dvd _ div,← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd right,
    Nat.add_zero] at idx
  have info := middle_bounds mem lt idx
  exact ⟨info.1,info.2.2.2⟩

end Classification.General.ExitEval

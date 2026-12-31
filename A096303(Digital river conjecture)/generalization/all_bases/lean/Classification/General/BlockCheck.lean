import Classification.General.BlockScan
import Classification.General.BlockSearch
import Classification.General.BlockLine

/-!
The only property used of the proposed table is the result of the
two finite scans. The remaining checks certify digit updates, phases,
rounded prices, jump bounds and the strict integer margin.
-/
namespace Classification.General.Block

open Eval
open OrderedCharge (weight Quote)
open LinePortion

variable {J : Job} {t : Tables} {table : Array Nat} {r : Obstruction.Row}
  {i g a : Nat} {c : Int}

/-- Verify the small arrays separately, so they are read once for
all applications of a given graph. -/
def arrays (J : Job) (t : Tables) : Bool :=
  allBelow (fun x => t.step[x]?.getD 0 == x + digits J.b x + J.cut) J.P &&
  allBelow (fun i => t.phase[i]?.getD 0 == 2^i*J.x % (J.b-1)) J.ell &&
  allBelow (fun i => decide (Quote (weight J.b) (t.pay[i+1]?.getD 0) J.S
    (↑(i+1 : Nat)-J.cut))) (J.cut+J.high)

/-- The two jump tests and the initial truncation price are independent
of the proposal and of any native numerical routines. -/
def fixed (J : Job) : Bool :=
  let z := weight J.b
  let d := J.W+1-J.k*(J.b-1)
  decide (11 ≤ J.b ∧ 0 < J.ell ∧ 0 < J.k ∧ 0 < J.W ∧ J.W < J.P ∧ 0 < J.S ∧
    0 < J.C ∧ Quote z J.C J.S (-↑J.cut) ∧ J.k*(J.b-1) ≤ J.W ∧
    J.W + 3*J.b ≤ J.P ∧
    J.C*highFactor z J.b*z.n^d ≤ J.S*lowFactor z J.b*z.q^d ∧
    highFactor z J.b*z.n^(3*J.b) ≤ lowFactor z J.b*z.q^(3*J.b))

def enough (J : Job) (a : Nat) : Bool :=
  let F := factor J.b
  decide (F*(J.b^a * J.S * baseMass J.b^(J.k-1)) <
    (F-(J.b^(J.b-1))^3) * ((J.b-1)^a * (J.b^(J.b-1))^(J.k-1)*J.C))

theorem arrays_step (ok : arrays J t = true) : GoodStep J t := by
  intro x hx
  have check := checked_at (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 hx
  exact beq_iff_eq.mp check

theorem arrays_phase (ok : arrays J t = true) : GoodPhase J t := by
  intro i hi
  have check := checked_at (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 hi
  exact beq_iff_eq.mp check

theorem arrays_pay (ok : arrays J t = true) (table : Array Nat)
    (e : Int) (lo : -↑J.cut < e) (hi : e ≤ J.high) :
    Quote (weight J.b) ((J.data t table).price e) J.S e := by
  let i := (e+J.cut-1).toNat
  have bound : i < J.cut+J.high := by unfold i; omega
  have all := (Bool.and_eq_true_iff.mp ok).2
  have quote := of_decide_eq_true (checked_at all bound)
  rw [show (↑(i+1 : Nat)-J.cut : Int)=e by unfold i; omega,
    show i+1=(e+J.cut).toNat by unfold i; omega] at quote
  exact quote

theorem finite_graph (fit : Fits J r g) (basic : fixed J = true)
    (values : arrays J t = true) (order : ordered J table J.P 0 0 = true)
    (tests : edges J t table = true) : Graph r g (J.data t table) := by
  unfold fixed at basic
  obtain ⟨hb,ell,k,W,small,S,C,cut,_⟩ := of_decide_eq_true basic
  have base := fit.1
  have period := fit.2.2.1
  refine ⟨by omega,by omega,k,⟨W,?_⟩,S,C,?_,?_,?_,?_,?_,?_⟩
  · rw [← base]; exact small
  · rw [← base]; exact cut
  · rw [← base]
    exact arrays_pay values table
  · intro x _ i _
    exact node_bound J table x i
  · intro x h i _
    change atNode J table x i = _
    rw [atNode,if_pos (show x < J.W from h)]
  · rw [← base,← period]
    exact fun _ hx _ far _ hi _ hj => free order hx far hi hj
  intro u hu x hx start i hi live δ low high legal
  rw [← base] at hx low
  rw [← period] at hi
  exact edges_sound fit (by omega) (arrays_step values) (arrays_phase values) tests
    hu hx start hi live low high legal

theorem jumps_of_fixed (ok : fixed J = true) (t : Tables) (table : Array Nat) :
    JumpBounds J.b (J.data t table) := by
  unfold fixed at ok
  obtain ⟨_,_,_,_,_,_,_,_,floor,room,first,second⟩ := of_decide_eq_true ok
  exact ⟨floor,room,first,second⟩

theorem margin_of_enough (ok : enough J a = true) (t : Tables) (table : Array Nat) :
    Margin J.b (J.data t table) a := by
  unfold enough at ok
  have trueTest := of_decide_eq_true ok
  exact trueTest

/-- The finite implications hold for any phase group covered by this
job, including all groups in the unrestricted case. -/
theorem checked_speed (hr : r ∈ Obstruction.rows) (fit : Fits J r g)
    (basic : fixed J = true) (values : arrays J (build J) = true)
    (price : enough J a = true) (ok : Search.accepts J = true)
    (line : Realizes r.b c 1 (Matched.Group r g)) : (a : Int)+1 ≤ c := by
  have G := finite_graph fit basic values (Bool.and_eq_true_iff.mp ok).1
    (Bool.and_eq_true_iff.mp ok).2
  apply G.coefficient hr _ _ line
  · rw [← fit.1]
    exact jumps_of_fixed basic _ _
  rw [← fit.1]
  exact margin_of_enough price _ _

end Classification.General.Block

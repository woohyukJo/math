import Classification.General.RevBlockCheck
import Classification.General.RevBlockGrid

/-! Only the signed coefficient, the time allowance and the row
identifier vary between uses of an accepted graph. -/
namespace Classification.General.RevBlock.Eval
open Block Mass
open OrderedCharge (weight)

variable {r : Obstruction.Row} {J : Job} {t : Task} {w K E s : Nat} {a A : Int}

theorem scalar_sound (ok : scalar J a w = true) : Grid J.b J.k J.C J.S a w := by
  obtain ⟨size,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true size
  refine ⟨lo,hi,?_⟩
  intro j low high
  have check := Block.Eval.checked_at tests high
  change (if first J.b ≤ j then _ else _) = true at check
  rw [if_pos low] at check
  obtain ⟨startOK,finishOK,clockOK,strict⟩ := of_decide_eq_true check
  refine ⟨startOK,finishOK,clockOK,?_⟩
  let b := J.b
  let z := weight b
  let F := factor b
  let T := b^(b-1)
  let G := baseMass b
  let X := cumulative z b 4 (start b J.k j)
  let Y := cumulative z b 4 (finish b J.k j)
  let U := cumulative z b 4 (clock w j)
  change F * (divr b a * (J.C * (X*T^2)) + num b a * J.S * (U*G^2)) <
    divr b a * J.C * ((F-T^3) * (Y*T^2))
  calc
    _ = F*divr b a*J.C*T^2*X + F*num b a*J.S*G^2*U := by
      rw [Nat.mul_add]; ac_rfl
    _ < divr b a * J.C * (F-T^3) * T^2 * Y := strict
    _ = _ := by ac_rfl

def prelim (t : Task) := fixed t.job
def tables (t : Task) := arrays t.job (Block.Eval.build t.job)

theorem checked (hr : r ∈ Obstruction.rows) (fit : Fits t.job r)
    (basic : prelim t = true) (values : tables t = true) (tests : validate t = true)
    (mem : (a,w) ∈ t.grids) (cheap : a ≤ A)
    (deep : first r.b*r.b^(s+2) ≤ K) (delay : E ≤ w*r.b^(s+2)) :
    Estimate r A E K := by
  obtain ⟨run,prices⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨sorted,edges⟩ := Bool.and_eq_true_iff.mp run
  have G := finite_graph fit basic values sorted edges
  have price : scalar t.job a w = true := List.all_eq_true.mp prices (a,w) mem
  have big := jumps_of_fixed basic (Block.Eval.build t.job)
    (propose t.job (Block.Eval.build t.job))
  rw [fit.1] at big
  have grid := scalar_sound price
  rw [fit.1] at grid
  intro lo hi f init span clock path
  exact G.estimate hr big cheap grid deep delay init span clock path

end Classification.General.RevBlock.Eval

import Classification.General.RevBlockEval
import Classification.General.RevBlockGraph
import Classification.General.BlockCheck

/-! Soundness of the two reverse graph scans. The phase progression
has reversed sign, and the free jump bound has one slot rather than b. -/
namespace Classification.General.RevBlock.Eval

open Block
open Block.Eval (Tables atNode checked_at row_le node_bound GoodStep GoodPhase)
variable {J : Job} {t : Tables} {table : Array Nat} {n i j x y h k e : Nat}
  {r : Obstruction.Row} {δ : Int}

theorem earlier_now (past : ∀ y, y+jump J < k → ∀ j < J.ell, atNode J table y j ≤ h)
    (far : y+jump J ≤ k) (small : j < J.ell) :
    atNode J table y j ≤ farMax J table k h := by
  rw [farMax,if_pos (by omega)]
  by_cases exactRow : y+jump J = k
  · rw [show k-jump J=y by omega]
    exact Nat.le_trans (row_le small) (Nat.le_max_right _ _)
  exact Nat.le_trans (past y (by omega) j small) (Nat.le_max_left _ _)

theorem order_sound (check : order J table n k h = true)
    (past : ∀ y, y+jump J < k → ∀ j < J.ell, atNode J table y j ≤ h)
    (lo : k ≤ x) (hi : x < k+n) (far : y+jump J ≤ x)
    (live : i < J.ell) (small : j < J.ell) :
    atNode J table y j ≤ atNode J table x i := by
  induction n generalizing k h with
  | zero => omega
  | succ n ih =>
    rw [order] at check
    split at check
    · rename_i current
      by_cases start : x = k
      · subst x
        exact Nat.le_trans (earlier_now past far small)
          (of_decide_eq_true (checked_at current live))
      exact ih check (fun _ lt _ hb => earlier_now past (by omega) hb)
        (by omega) (by omega)
    contradiction

theorem free (ok : order J table J.P 0 0 = true)
    (hx : x < J.P) (far : y+jump J ≤ x)
    (hi : i < J.ell) (hj : j < J.ell) :
    atNode J table y j ≤ atNode J table x i :=
  order_sound ok (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    (Nat.zero_le _) (by omega) far hi hj

def Fits (J : Job) (r : Obstruction.Row) :=
  J.b = r.b ∧ J.x = r.x ∧ J.ell = r.ell

theorem base_index (fit : Fits J r) (ph : GoodPhase J t) (hi : i < J.ell)
    (pos : 0 < e) (index : (e:Int) = J.cut-δ) (law : Legal r x i δ) :
    base J t x i = 1+(e-1)%(J.b-1) := by
  unfold Legal at law
  rw [← fit.1,← fit.2.1] at law
  rw [base,ph i hi]
  apply congrArg (1+·)
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  let d := 2^i*J.x%(J.b-1)
  rw [show (↑(x+J.cut+d : Nat) : Int)-↑(e-1:Nat) = x+δ+1+d by omega]
  exact law

theorem cap (_fit : Fits J r) : target r (J.data t table) i y ≤ J.C := by
  rw [target]
  split
  · exact Nat.le_refl _
  exact node_bound _ _ _ _

theorem point_sound (fit : Fits J r) (hb : 2 ≤ J.b)
    (good : GoodStep J t) (ph : GoodPhase J t) (hx : x < J.P) (hi : i < J.ell)
    (low : -↑J.low ≤ δ) (upper : δ < J.cut) (law : Legal r x i δ)
    (move : trial r.b 0 x δ = y) (test : point J t table x i = true) :
    target r (J.data t table) i y ≤ atNode J table x i + (J.data t table).pay r.b (-δ) := by
  by_cases full : J.C ≤ atNode J table x i
  · exact Nat.le_trans (cap fit) (Nat.le_trans full (Nat.le_add_right _ _))
  simp only [point,if_neg full] at test
  let e := ((J.cut:Int)-δ).toNat
  have index : (e:Int) = J.cut-δ := by unfold e; omega
  have pos : 0 < e := by omega
  have init := base_index fit ph hi pos index law
  let j := (e-1)/(J.b-1)
  have le : j < (J.cut+J.low)/(J.b-1)+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < J.b-1)).mpr
      (Nat.le_trans (Nat.div_mul_le_self (e-1) (J.b-1)) (by omega)))
  have eq : base J t x i + j*(J.b-1) = e := by
    rw [init,Nat.add_assoc,Nat.mul_comm j]
    unfold j
    rw [Nat.mod_add_div]
    omega
  have hb' := fit.1
  have index' : (e:Int) = ↑J.cut+(↑(0:Nat):Int)-δ := by omega
  have cost := Block.Eval.pay_eq (t:=t) (table:=table) hb' pos (by omega) index' low
  rw [Int.ofNat_zero,Int.zero_sub] at cost
  have next := Block.Eval.step_eq hb' good hx index'
  rw [move] at next
  have res : (t.step[x]?.getD 0)-e = y := by omega
  have found := checked_at test le
  simp only [eq,if_pos (by omega : e ≤ J.cut+J.low ∧ e ≤ t.step[x]?.getD 0),
    decide_eq_true_eq,res] at found
  rw [target,advance,← fit.2.2, cost,show (J.data t table).size r.b = J.P by rw [← hb'];rfl]
  exact found

theorem finite_graph (fit : Fits J r) (basic : fixed J = true)
    (values : arrays J t = true) (sorted : order J table J.P 0 0 = true)
    (tests : edges J t table = true) : Graph r (J.data t table) := by
  unfold fixed at basic
  obtain ⟨hb,ell,k,W,small,S,C,cut,_⟩ := of_decide_eq_true basic
  have baseEq := fit.1
  have period := fit.2.2
  refine ⟨by omega,by omega,k,⟨W,?_⟩,S,C,?_,?_,?_,?_,?_,?_⟩
  · rw [← baseEq]; exact small
  · rw [← baseEq]; exact cut
  · rw [← baseEq]
    exact arrays_pay values table
  · intro x _ i _
    exact node_bound J table x i
  · intro x h i _
    change atNode J table x i = _
    rw [atNode,if_pos (show x < J.W from h)]
  · rw [← baseEq,← period]
    exact fun _ hx _ far _ hi _ hj => free sorted hx far hi hj
  intro x hx i hi δ low upper legal y move
  rw [← baseEq] at hx low
  rw [← period] at hi
  unfold edges at tests
  have all := checked_at tests hx
  exact point_sound fit (by omega) (arrays_step values) (arrays_phase values)
    hx hi low upper legal move (checked_at all hi)

end Classification.General.RevBlock.Eval

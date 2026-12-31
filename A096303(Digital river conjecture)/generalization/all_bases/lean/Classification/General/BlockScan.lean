import Classification.General.BlockWalk

/-!
One positive congruence progression enumerates every signed offset
of a legal transition. The proof handles the residue zero and arbitrary
composite bases, and checks the distinction between a restricted slot
and an unrestricted phase.
-/
namespace Classification.General.Block.Eval

variable {J : Job} {t : Tables} {table : Array Nat} {r : Obstruction.Row}
  {g x i u e : Nat} {δ : Int}

def GoodPhase (J : Job) (t : Tables) : Prop :=
  ∀ i < J.ell, t.phase[i]?.getD 0 = 2^i * J.x % (J.b-1)

theorem allowed_slot (fit : Fits J r g) (hi : i < J.ell) (slot : Slot r g i u) :
    allowed J i u = true := by
  rcases fit.2.2.2 with none|⟨someSlot,groups,div⟩
  · rw [allowed,none]
  rw [allowed,someSlot]
  have eq := slot (by rw [groups,← fit.1]; exact div)
  rw [groups,Nat.mod_eq_of_lt hi] at eq
  exact beq_iff_eq.mpr eq

theorem first_index (fit : Fits J r g) (hb : 2 ≤ J.b) (ph : GoodPhase J t)
    (hi : i < J.ell) (pos : 0 < e)
    (index : (e : Int) = J.cut + (u : Int) - δ) (law : Legal r x i u δ) :
    first J t x i = 1 + (e-1)%(J.b-1) := by
  unfold Legal at law
  rw [← fit.1,← fit.2.1] at law
  have small := Nat.mod_lt (2^i*J.x) (by omega : 0 < J.b-1)
  let d := 2^i*J.x % (J.b-1)
  have canon : (d : Int) % ↑(J.b-1 : Nat) = d := by
    rw [← Int.ofNat_emod,Nat.mod_eq_of_lt small]
  have mod : ((x : Int)+J.cut-2-d) % ↑(J.b-1 : Nat) =
      (↑(e-1 : Nat) : Int) % ↑(J.b-1 : Nat) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (x : Int)+J.cut-2-d-↑(e-1 : Nat)=x+δ-u-1-d by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,canon]
    exact law
  rw [first,ph i hi,mod,← Int.ofNat_emod,Int.toNat_ofNat]

theorem point_sound (fit : Fits J r g) (hb : 2 ≤ J.b)
    (good : GoodStep J t) (ph : GoodPhase J t)
    (hu : u < r.b) (hx : x < J.P) (hi : i < J.ell) (slot : Slot r g i u)
    (low : -↑(J.low) ≤ δ) (upper : δ < (J.cut : Int)+u)
    (law : Legal r x i u δ) (test : point J t table x u i = true) :
    remaining r (J.data t table) δ (r.b-u) x i ≤ atNode J table x i := by
  have active := allowed_slot fit hi slot
  rw [point,if_pos active] at test
  by_cases cap : J.C ≤ atNode J table x i
  · exact Nat.le_trans (remain_cap _ _ _ _ _ _ _ _) cap
  simp only [if_neg cap] at test
  let e := ((J.cut : Int)+u-δ).toNat
  have index : (e : Int) = J.cut + (u : Int) - δ := by unfold e; omega
  have pos : 0 < e := by omega
  have init := first_index fit hb ph hi pos index law
  let j := (e-1)/(J.b-1)
  have le : j < (J.cut+u+J.low)/(J.b-1)+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < J.b-1)).mpr
      (Nat.le_trans (Nat.div_mul_le_self (e-1) (J.b-1)) (by omega)))
  have eq : first J t x i + j*(J.b-1) = e := by
    rw [init,Nat.add_assoc,Nat.mul_comm j]
    unfold j
    rw [Nat.mod_add_div]
    omega
  have found := checked_at test le
  simp only [eq,if_pos (by omega : e ≤ J.cut+u+J.low),decide_eq_true_eq] at found
  have base := fit.1
  apply walk_sound (t:=t) (u:=u) good fit.1 fit.2.2.1 (by omega) hx hi pos index low
  rw [← base]
  exact found

theorem edges_sound (fit : Fits J r g) (hb : 2 ≤ J.b)
    (good : GoodStep J t) (ph : GoodPhase J t)
    (test : edges J t table = true)
    (hu : u < r.b) (hx : x < J.P) (entry : u = 0 ∨ x < J.W)
    (hi : i < J.ell) (slot : Slot r g i u)
    (low : -↑(J.low) ≤ δ) (upper : δ < (J.cut : Int)+u) (law : Legal r x i u δ) :
    remaining r (J.data t table) δ (r.b-u) x i ≤ atNode J table x i := by
  have base := fit.1
  have start : u < (if x < J.W then J.b else 1) := by split <;> omega
  unfold edges at test
  have cell := checked_at test hx
  have row := checked_at cell start
  exact point_sound fit hb good ph hu hx hi slot low upper law (checked_at row hi)

end Classification.General.Block.Eval

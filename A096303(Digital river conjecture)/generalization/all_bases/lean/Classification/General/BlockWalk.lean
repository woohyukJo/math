import Classification.General.BlockOrder

/-!
Soundness of the complete forward clock word evaluated on nonnegative
indices. The accumulated price may saturate at the cap. An exit through
the lower boundary needs no payment. For all other outcomes the checked
destination is the one reached by iterating the signed recurrence.
-/
namespace Classification.General.Block.Eval

variable {J : Job} {t : Tables} {table : Array Nat} {r : Obstruction.Row}
  {g n x i u e z : Nat} {δ : Int}

def GoodStep (J : Job) (t : Tables) : Prop :=
  ∀ x < J.P, t.step[x]?.getD 0 = x + digits J.b x + J.cut

theorem remain_cap (J : Job) (t : Tables) (table : Array Nat)
    (r : Obstruction.Row) (δ : Int) (n x i : Nat) :
    remaining r (J.data t table) δ n x i ≤ J.C := by
  induction n generalizing x i with
  | zero => exact node_bound _ _ _ _
  | succ n ih =>
    rw [remaining]
    apply Nat.le_trans (Nat.sub_le _ _)
    split
    · exact Nat.zero_le _
    split
    · exact Nat.le_refl _
    exact ih _ _

theorem pay_eq (base : J.b = r.b) (pos : 0 < e) (upper : u < r.b)
    (index : (e : Int) = J.cut + (u : Int) - δ)
    (low : -↑(J.low) ≤ δ) :
    (J.data t table).pay r.b (↑u-δ) = t.pay[e]?.getD 0 := by
  have size : ((J.data t table).high r.b) = J.low+(J.b-1) := by
    rw [← base]
    change (J.k+8+1)*(J.b-1) = (J.k+8)*(J.b-1)+(J.b-1)
    rw [Nat.succ_mul]
  have first : ¬(u : Int)-δ ≤ -↑((J.data t table).cut) := by
    change ¬(u : Int)-δ ≤ -↑J.cut
    omega
  have second : (u : Int)-δ ≤ ↑((J.data t table).high r.b) := by omega
  rw [Data.pay,if_neg first,if_pos second]
  change t.pay[(↑u-δ+↑J.cut).toNat]?.getD 0 = _
  rw [show (↑u-δ+↑J.cut).toNat=e by omega]

theorem step_eq (base : J.b = r.b) (good : GoodStep J t)
    (inside : x < J.P) (index : (e : Int) = J.cut + (u : Int) - δ) :
    trial r.b u x δ = (↑(t.step[x]?.getD 0) : Int)-e := by
  rw [good x inside,trial,← base]
  omega

/-- Check a suffix with initial balance z. Only the terminal phase
matters in the check, so the recursive evaluator needs no phase array. -/
theorem walk_sound (good : GoodStep J t)
    (base : J.b = r.b) (period : J.ell = r.ell)
    (length : n+u = r.b) (inside : x < J.P) (valid : i < J.ell)
    (pos : 0 < e) (index : (e : Int) = J.cut + (u : Int) - δ)
    (low : -↑(J.low) ≤ δ)
    (test : let out := walk t.step t.pay J.P J.C n x e z
            target J table out ((i+n)%J.ell) ≤ out.2) :
    remaining r (J.data t table) δ n x i ≤ z := by
  induction n generalizing x i u e z with
  | zero =>
    simp only [walk, Nat.add_zero,Nat.mod_eq_of_lt valid,target,if_neg (Nat.not_le.mpr inside)] at test
    exact test
  | succ n ih =>
    have slots : u < r.b := by omega
    have amount := pay_eq (t:=t) (table:=table) base pos slots index low
    let P := J.P
    let D := J.data t table
    let y := t.step[x]?.getD 0
    let paid := z + t.pay[e]?.getD 0
    have size : D.size r.b = P := by rw [← base]; rfl
    have next : trial r.b u x δ = (y : Int)-e := step_eq base good inside index
    rw [remaining,show r.b-(n+1)=u by omega,amount]
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.add_comm z]
    by_cases neg : y < e
    · rw [if_pos (by omega : trial r.b u x δ < 0)]
      exact Nat.zero_le _
    rw [if_neg (by omega : ¬ trial r.b u x δ < 0)]
    have upper : (↑(D.size r.b) : Int) ≤ trial r.b u x δ ↔ P ≤ y-e := by omega
    by_cases full : J.C ≤ paid
    · split
      · exact Nat.le_trans full (Nat.le_of_eq (Nat.add_comm _ _))
      exact Nat.le_trans (remain_cap _ _ _ _ _ _ _ _) (Nat.le_trans full
        (Nat.le_of_eq (Nat.add_comm _ _)))
    have step : walk t.step t.pay J.P J.C (n+1) x e z =
        if P ≤ y-e then (P,paid) else walk t.step t.pay P J.C n (y-e) (e+1) paid := by
      rw [walk]
      simp only [show ¬J.C ≤ z+t.pay[e]?.getD 0 from full,if_false,
        show ¬t.step[x]?.getD 0 < e from neg]
      rfl
    rw [step] at test
    by_cases crossed : P ≤ y-e
    · rw [if_pos (upper.mpr crossed)]
      rw [if_pos crossed] at test
      have paidCap : J.C ≤ paid := by
        simpa only [target,P,Nat.le_refl,if_true] using test
      exact (full paidCap).elim
    rw [if_neg (mt upper.mp crossed), show (trial r.b u x δ).toNat=y-e by omega]
    rw [if_neg crossed] at test
    have phase : (advance r i+n)%J.ell = (i+(n+1))%J.ell := by
      rw [advance,← period,Nat.mod_add_mod,show i+1+n=i+(n+1) by omega]
    have nextSlot : advance r i < J.ell := by
      unfold advance
      rw [← period]
      exact Nat.mod_lt _ (by omega)
    rw [Nat.add_comm]
    apply ih (u:=u+1) (e:=e+1) (z:=paid) (by omega) (Nat.lt_of_not_ge crossed)
      nextSlot (by omega) (by omega)
    rw [phase]
    exact test

end Classification.General.Block.Eval

import Classification.General.RecoverCover

/-! All short-order intervals and their cutoffs agree with the
signed lower words and with the twenty centered requests. -/
namespace Classification.General.RecoverEval

open Recover

variable {r : Obstruction.Row} {A : Int} {g n first : Nat}
  {js : List Job} {u : ExitEval.Job} {us : List ExitEval.Job}

theorem divide_sound (ok : divide n first us js = true) (mem : u ∈ us)
    (sub : ∀ j ∈ js, j ∈ roster) : signedCheck roster u = true := by
  induction n generalizing first us js with
  | zero =>
    rw [divide] at ok
    have pass := List.all_eq_true.mp ok _ mem
    obtain ⟨j,hj,fit⟩ := List.any_eq_true.mp pass
    exact List.any_eq_true.mpr ⟨j,sub _ hj,fit⟩
  | succ n ih =>
    rw [divide,Bool.and_eq_true] at ok
    by_cases left : u.b < first+2^n
    · exact ih ok.1 (List.mem_filter.mpr ⟨mem,decide_eq_true left⟩)
        (fun _ h => sub _ (List.mem_filter.mp h).1)
    exact ih ok.2 (List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.le_of_not_lt left)⟩)
      (fun _ h => sub _ (List.mem_filter.mp h).1)

theorem supported {a : Int} {E R m d : Nat}
    (key : roster.any (supports r.b r.x r.ell a E R m d) = true) :
    ∃ J ∈ roster, Fits r a E R m d J := by
  obtain ⟨J,inList,good⟩ := List.any_eq_true.mp key
  obtain ⟨b,x,ell,cost,width,wait,level,depth⟩ := of_decide_eq_true good
  exact ⟨J,inList,b,x,ell,cost,width,wait,level,depth⟩

theorem signed (pass : roster.all checked = true)
    (hr : r ∈ Obstruction.rows) (mem : u ∈ ExitEval.roster)
    (key : ExitEval.usable r g A u = true)
    (graph : ∀ K ≥ (if r.b < 22 then r.b^4 else r.b^3), RevBlock.Estimate r u.a (u.e*r.b^2) K) :
    Law r u.a u.allowance u.delay (u.h+2) := by
  have data := divide_sound partition mem (fun _ h => h)
  obtain ⟨hb,hx,period,_⟩ := of_decide_eq_true key
  rw [signedCheck,hb,hx,period] at data
  obtain ⟨J,found,fit⟩ := supported data
  obtain ⟨base,_,_,_,_,_,_,_,_,_,_,low,top,lev,_,_,emax,jlo,_⟩ :=
    of_decide_eq_true (ExitEval.shape_ok mem)
  rw [hb] at low
  apply combine hr fit (List.all_eq_true.mp pass _ found) low top _ _ (by omega)
    (Nat.le_refl _)
  · rw [ExitEval.Job.allowance,hb]
    unfold height
    split <;> rename_i part
    · rwa [if_pos part] at graph
    rwa [if_neg part] at graph
  · rw [ExitEval.Job.allowance,hb,Nat.pow_succ' (n:=2)]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [ExitEval.Job.delay,hb]
  exact Nat.le_mul_of_pos_left _ jlo

theorem centered (pass : roster.all checked = true)
    (hr : r ∈ Obstruction.rows) (mem : (r.b,r.x,g,A) ∈ ExitEval.centered)
    (graph : ∀ K ≥ r.b^4, RevBlock.Estimate r A (r.b^3) K) :
    Law r A (r.b^3) r.b 16 := by
  have key := List.all_eq_true.mp (List.all_eq_true.mp centers _ mem) r hr
  simp only [centerCheck,and_self,if_true,Bool.and_eq_true,decide_eq_true_eq] at key
  obtain ⟨J,found,fit⟩ := supported key.2
  apply combine hr fit (List.all_eq_true.mp pass _ found) key.1.1 key.1.2
    (Nat.le_refl _) (Nat.le_refl _) (by decide) (by unfold height; split <;> omega)
  exact graph

end Classification.General.RecoverEval

import Classification.General.RevBlockCover

/-! From the finite reverse table tests to the two recovery regimes. -/
namespace Classification.General.RevBlock.Eval

variable {r : Obstruction.Row} {J : ExitEval.Job} {n p g w K : Nat}
  {ts : List Task} {us : List ExitEval.Job} {A : Int}

theorem divide_sound (ok : divide n p us ts = true)
    (mem : J ∈ us) (sub : ∀ t ∈ ts, t ∈ tasks) : signedCheck tasks J = true := by
  induction n generalizing p us ts with
  | zero =>
    rw [divide] at ok
    have h := List.all_eq_true.mp ok J mem
    obtain ⟨t,ht,valid⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨t,sub _ ht,valid⟩
  | succ n ih =>
    rw [divide,Bool.and_eq_true] at ok
    by_cases left : J.b < p+2^n
    · exact ih ok.1 (List.mem_filter.mpr ⟨mem,decide_eq_true left⟩)
        (fun t h => sub t (List.mem_filter.mp h).1)
    exact ih ok.2 (List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.le_of_not_lt left)⟩)
      (fun t h => sub t (List.mem_filter.mp h).1)

theorem signed_key (mem : J ∈ ExitEval.roster) (use : ExitEval.usable r g A J = true) :
    tasks.any (supports r.b r.x r.ell J.a J.e) = true := by
  have ok := divide_sound split_ok mem (fun _ h => h)
  obtain ⟨base,x,ell,_⟩ := of_decide_eq_true use
  rwa [signedCheck,base,x,ell] at ok

theorem centered_key (hr : r ∈ Obstruction.rows) (mem : (r.b,r.x,g,A) ∈ ExitEval.centered) :
    tasks.any (supports r.b r.x r.ell A (centeredWidth r.b)) = true := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp center_ok _ mem) r hr
  simpa only [centerCheck,and_self,if_true] using ok

theorem lookup (key : tasks.any (supports r.b r.x r.ell A w) = true) :
    ∃ t ∈ tasks, Fits t.job r ∧ ∃ a, (a,w) ∈ t.grids ∧ a ≤ A := by
  obtain ⟨t,found,use⟩ := List.any_eq_true.mp key
  obtain ⟨shape,list⟩ := Bool.and_eq_true_iff.mp use
  obtain ⟨⟨a,v⟩,mem,ok⟩ := List.any_eq_true.mp list
  obtain ⟨le,eq⟩ := of_decide_eq_true ok
  change v=w at eq
  subst v
  have matchRow := of_decide_eq_true shape
  exact ⟨t,found,matchRow,a,mem,le⟩

theorem of_covered (hr : r ∈ Obstruction.rows) (values : tasks.all tables = true)
    (tests : tasks.all validate = true) (key : tasks.any (supports r.b r.x r.ell A w) = true)
    {s E : Nat} (deep : first r.b*r.b^(s+2) ≤ K) (delay : E ≤ w*r.b^(s+2)) :
    Estimate r A E K := by
  obtain ⟨t,member,fit,a,mem,cheap⟩ := lookup key
  intro lo hi f init span time path
  exact checked hr fit (List.all_eq_true.mp fixed_ok t member)
    (List.all_eq_true.mp values t member) (List.all_eq_true.mp tests t member)
    mem cheap deep delay init span time path

theorem signed (hr : r ∈ Obstruction.rows) (values : tasks.all tables = true)
    (tests : tasks.all validate = true) (mem : J ∈ ExitEval.roster)
    (use : ExitEval.usable r g A J = true)
    (deep : (if r.b < 22 then r.b^4 else r.b^3) ≤ K) :
    Estimate r J.a (J.e*r.b^2) K := by
  have depth : first r.b*r.b^(0+2) ≤ K := by
    rw [first]
    split at deep <;> rename_i h
    · rw [if_pos h,← Nat.pow_add]
      exact deep
    rw [if_neg h,← Nat.pow_succ']
    exact deep
  intro lo hi f init span time path
  exact of_covered hr values tests (signed_key mem use) depth (Nat.le_refl _)
    init span time path

theorem centered (hr : r ∈ Obstruction.rows) (values : tasks.all tables = true)
    (tests : tasks.all validate = true) (mem : (r.b,r.x,g,A) ∈ ExitEval.centered)
    (deep : r.b^4 ≤ K) : Estimate r A (r.b^3) K := by
  let s := if r.b < 22 then 0 else 1
  have depth : first r.b*r.b^(s+2) ≤ K := by
    unfold s first
    split
    · rw [← Nat.pow_add]; exact deep
    rw [← Nat.pow_succ']; exact deep
  have limit : r.b^3 ≤ centeredWidth r.b*r.b^(s+2) := by
    unfold centeredWidth s
    split
    · rw [← Nat.pow_succ']; exact Nat.le_refl _
    rw [Nat.one_mul]; exact Nat.le_refl _
  intro lo hi f init span time path
  exact of_covered hr values tests (centered_key hr mem) depth limit init span time path

end Classification.General.RevBlock.Eval

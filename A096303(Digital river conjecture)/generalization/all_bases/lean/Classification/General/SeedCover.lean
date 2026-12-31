import Classification.General.SeedReject
import Classification.General.SeedInputs
import Classification.General.SeedCriterion

/-! One order-seven certificate per requested group. The local prices
and digit windows are exactly those checked previously. -/
namespace Classification.General.SeedEval

open Matched UnitTurn UnitEval Physical Physical.Post

variable {r : Obstruction.Row} {D : Requests.Data} {d : Int} {g i : Nat}
  {C : Case} {J : Job}

def same (u v : Job) :=
  decide (u.b=v.b ∧ u.x=v.x ∧ u.ell=v.ell ∧ u.g=v.g ∧ u.a=v.a ∧ u.ref=v.ref)

def fits (r : Obstruction.Row) (d : Int) (g : Nat) (C : Case) :=
  matchesGroup r d g C.job && decide (C.pick%r.groups=g) && jobs.any (same C.job)

def covers (r : Obstruction.Row) (D : Requests.Data) :=
  (List.range r.groups).all fun i => !needed r i || !(postWidth D (next r i) == 3) ||
    roster.any (fits r (D.C-1) (next r i))

theorem checked_rows : rows.all (fun u => covers u.1 u.2) = true := by decide +kernel

theorem count : roster.length = 29 := by decide +kernel

theorem identity {u v : Job} (h : same u v = true) : u = v := by
  cases u
  cases v
  simp only [same,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem prepare (hb : 43 ≤ r.b) (cost : d ≤ 1) (hr : r ∈ Obstruction.rows)
    (div : r.groups ∣ r.b^4) (fit : fits r d g C = true) (words : jobs.all checked = true) :
    (∃ p, Group r g p ∧ Ready C p) ∧ C.job.b=r.b ∧ C.job.a+1=d := by
  obtain ⟨group,keys⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨matchRow,which⟩ := Bool.and_eq_true_iff.mp group
  obtain ⟨J,member,key⟩ := List.any_eq_true.mp keys
  have pass : checked C.job = true := List.all_eq_true.mp words _ ((identity key).symm ▸ member)
  have idx := of_decide_eq_true which
  obtain ⟨bEq,xEq,ellEq,_,aEq⟩ := of_decide_eq_true matchRow
  have right : C.job.a+1=d := by omega
  let p : Int := ↑(2^C.pick*r.x : Nat)
  have ok : Group r g p := ⟨C.pick,idx,rfl⟩
  have rot : Rotates (C.job.b^4) (Group r g) := by
    rw [bEq]
    exact turn4 div g
  have word : Window C.job.b (C.job.a+1) (Group r g) 4
      (floor C.job.b) (start C.job.b) (C.job.b^5) := by
    rw [bEq,right]
    exact window hb cost hr div matchRow pass
  have labels (k : Nat) :
      PeakWord.CellPhases C.job.b ↑(2^k*r.x : Nat) (tags C.job k) := by
    rw [bEq]
    intro j h
    rw [tags,bEq,ellEq,xEq]
    exact PeakWord.rotationPhase_sound hr k j h
  have base : 43 ≤ C.job.b := by omega
  have le : C.job.a+1 ≤ 1 := by omega
  refine ⟨⟨p,ok,base,le,?_,?_,?_⟩,bEq,right⟩
  · intro t
    unfold p
    rw [label,bEq,xEq,ellEq,← Int.ofNat_emod,return_mod (Obstruction.row_period hr).hit,
      Int.ofNat_emod,Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^t),Int.natCast_pow,Int.ofNat_two]
  · exact fun k hk => late base le ok rot word pass (labels _) hk
  intro test
  have shifted := labels (C.job.b^6+C.pick)
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^_),Int.natCast_pow,Int.ofNat_two] at shifted
  have allowed : Group r g ((2:Int)^(C.job.b^6)*p) :=
    rot _ (Nat.pow_dvd_pow _ (by decide : 4 ≤ 6)) p ok
  intro lo hi x enter order init path tag
  exact late base le allowed rot word pass shifted (Nat.le_refl _) test enter order init path tag

theorem seed (words : jobs.all checked = true) (tested : roster.all begins = true)
    (suffixes : roster.all Long.tail = true) (long : Long.passed = true)
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) : Seed r (D.C-1) (next r i) := by
  have guard := List.all_eq_true.mp (List.all_eq_true.mp checked_rows _ mem) i
    (List.mem_range.mpr hi)
  simp only [use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,List.any_eq_true] at guard
  obtain ⟨C,member,matchRow⟩ := guard
  obtain ⟨⟨p,group,ready⟩,bEq,aEq⟩ := prepare (wide_facts mem hi use width).1
    (ceiling mem hi use width) (row mem) (marked_div mem hi use width) matchRow words
  have ruled : Reject C.job.b (C.job.a+1) p 7 (UnitPrice.cap C.job.b 7) :=
    reject ready (List.all_eq_true.mp tested C member) (List.all_eq_true.mp suffixes C member) long
  rw [bEq,aEq] at ruled
  exact ⟨p,group,ruled⟩

end Classification.General.SeedEval

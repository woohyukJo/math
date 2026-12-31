import Classification.General.UnitChain
import Classification.General.UnitInputs
import Classification.General.UnitSeven

/-! The exact relation between the 29 arithmetic jobs and the
four-digit comparison in the transfer theorem. -/
namespace Classification.General.UnitEval

open Matched Physical Physical.Post

variable {b g i lo hi : Nat} {d p c : Int} {x : Nat → Nat} {J : Job}
    {r : Obstruction.Row} {D : Requests.Data}

def matchesGroup (r : Obstruction.Row) (d : Int) (g : Nat) (J : Job) :=
  decide (J.b=r.b ∧ J.x=r.x ∧ J.ell=r.ell ∧ J.g=g ∧ J.a=d-1)

def requested (r : Obstruction.Row) (data : Requests.Data) :=
  (List.range r.groups).all fun i =>
    !needed r i || !(postWidth data (next r i) == 3) ||
      jobs.any (matchesGroup r (data.C-1) (next r i))

theorem covers : rows.all (fun v => requested v.1 v.2) = true := by decide +kernel

theorem count : jobs.length = 29 := by decide +kernel

theorem find (mem : (r,D) ∈ rows) (hi : i < r.groups)
    (use : needed r i = true) (width : postWidth D (next r i) = 3) :
    ∃ J ∈ jobs, matchesGroup r (D.C-1) (next r i) J = true := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp covers _ mem) i (List.mem_range.mpr hi)
  simpa only [use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,
    List.any_eq_true] using check

/-- A direct test at d-1 controls the entire range of costs below d.
The stronger five-digit limit is also useful for the initial seed. -/
theorem window (hb : 43 ≤ r.b) (cost : d ≤ 1) (hr : r ∈ Obstruction.rows)
    (div : r.groups ∣ r.b^4) (matchRow : matchesGroup r d g J = true)
    (pass : checked J = true) :
    UnitTurn.Window r.b d (Group r g) 4 (floor r.b) (start r.b) (r.b^5) := by
  intro c p lo hi x le order stop init seg group phase
  have base : 2 ≤ r.b := by omega
  have top := room hb
  have height := extra hb
  have allow : x lo ≤ floor r.b ∨ (lo=0 ∧ x lo ≤ start r.b) := init
  by_cases cheap : c ≤ -↑(r.b-1 : Nat)
  · obtain ⟨up,endpt⟩ := cheap_run (η:=0) hb (by omega : c+↑(0:Nat) ≤ -↑(r.b-1 : Nat))
      order seg (by simpa using allow)
    refine ⟨by omega,fun eq => ⟨by omega,fun low => ?_⟩⟩
    have wide := Nat.pow_le_pow_right (by omega : 0 < r.b) (by decide : 1 ≤ 4)
    rw [Nat.pow_one] at wide
    have := endpt (by omega) (by omega)
    omega
  let η := (d-1-c).toNat
  have shift : c+η = d-1 := by unfold η; omega
  have small : η ≤ r.b-1 := by omega
  obtain ⟨k,hk,rfl⟩ := group
  obtain ⟨bEq,xEq,ellEq,gEq,aEq⟩ := of_decide_eq_true matchRow
  have four : Nat.gcd r.ell (r.b^4) = r.groups :=
    Nat.dvd_antisymm (PeakWord.four_divides hr)
      (Nat.dvd_gcd (Obstruction.row_groups hr).2.1 div)
  have period := Obstruction.row_period hr
  have key : k%r.ell % Nat.gcd J.ell (J.b^4) = J.g := by
    rw [ellEq,bEq,four,gEq,Nat.mod_mod_of_dvd k (Obstruction.row_groups hr).2.1,hk]
  obtain ⟨ref,tests⟩ := Bool.and_eq_true_iff.mp pass
  have val := List.all_eq_true.mp tests (k%r.ell) (List.mem_range.mpr
    (by rw [ellEq]; exact Nat.mod_lt _ period.pos))
  rw [if_pos key,decide_eq_true_eq,bEq,aEq] at val
  have safe := (Bool.and_eq_true_iff.mp ref).2
  rw [bEq] at safe
  have label : PeakWord.CellPhases r.b ↑(2^k*r.x : Nat) (tags J (k%r.ell)) := by
    intro j hj
    rw [tags,bEq,ellEq,xEq,Nat.add_mod_mod]
    exact PeakWord.rotationPhase_sound hr k j hj
  have h := result hb (by omega : d-1 ≤ 1) (of_decide_eq_true (Bool.and_eq_true_iff.mp ref).1)
    safe small shift label (Nat.zero_le _) val (by simp) order stop seg phase (by
      rw [Nat.zero_mul]; omega)
  refine ⟨h.1,fun eq => ?_⟩
  have := h.2 eq
  unfold floor start at *
  exact ⟨by omega,by omega⟩

theorem short (tests : jobs.all checked = true) (mem : (r,D) ∈ rows)
    (hi : i < r.groups) (use : needed r i = true) (width : postWidth D (next r i) = 3) :
    UnitTurn.Short r.b (D.C-1) (Group r (next r i)) := by
  obtain ⟨J,j,fit⟩ := find mem hi use width
  have hb := (wide_facts mem hi use width).1
  have h : UnitTurn.Window r.b (D.C-1) (Group r (next r i)) 4
      (floor r.b) (start r.b) (r.b^5) :=
    window hb (UnitTurn.ceiling mem hi use width) (row mem)
      (UnitTurn.marked_div mem hi use width) fit (List.all_eq_true.mp tests J j)
  intro c p lo t x low order stop init seg ok phase
  obtain ⟨up,exit⟩ := h low order stop init seg ok phase
  exact ⟨Nat.lt_of_lt_of_le up (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 7)),exit⟩

end Classification.General.UnitEval

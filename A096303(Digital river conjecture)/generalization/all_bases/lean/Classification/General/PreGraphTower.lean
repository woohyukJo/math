import Classification.General.PreGraphLink

/-! The first table contributes at most one record per rotation phase. The resulting loss bound holds uniformly at all sufficiently large orders of each actual row. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

open Physical.Pre (FastRecords First)
variable {row : Obstruction.Row} {D : Requests.Data}

def period (row : Obstruction.Row) := row.ell/row.groups

theorem periods (hr : row ∈ Obstruction.rows) :
    0<period row ∧ period row*row.groups=row.ell := by
  have eq := Nat.div_mul_cancel (Obstruction.row_groups hr).2.1
  have positive := (Obstruction.row_period hr).pos
  unfold period
  refine ⟨?_,eq⟩
  by_cases e : row.ell/row.groups=0
  · rw [e,Nat.zero_mul] at eq;omega
  exact Nat.pos_of_ne_zero e

theorem first_size (hr : row ∈ Obstruction.rows)
    (data : FastRecords row D i g L U N P) : Fits P (period row) := by
  let label := fun j => PreTag.label row (row.groups*j+i)
  have small : Fits (fun j => j<period row) (period row) :=
    ⟨List.range (period row),by simp,by simp⟩
  apply small.map (R:=fun j c => PreTag.stamp row.b g c=label j)
  · intro c pc
    obtain ⟨j,hj,stamp⟩ := data.fixed.orbit hr pc
    have groups := (Obstruction.row_groups hr)
    have eq : (j%row.ell)%row.groups=i := by rw [Nat.mod_mod_of_dvd _ groups.2.1,hj]
    have div := Nat.div_add_mod (j%row.ell) row.groups
    have range := Nat.mod_lt j (Obstruction.row_period hr).pos
    refine ⟨(j%row.ell)/row.groups,?_,?_⟩
    · apply Nat.lt_of_mul_lt_mul_left (a:=row.groups)
      rw [Nat.mul_comm _ (period row),(periods hr).2];omega
    unfold label
    rw [stamp,show row.groups*((j%row.ell)/row.groups)+i=j%row.ell by omega]
    exact PreTag.label_eq hr (by rw [Nat.mod_mod])
  intro j _ c a pc pa l u
  exact data.single pc pa (l.trans u.symm)

theorem rules (hr : row ∈ Obstruction.rows) (hb : 128≤row.b)
    (span : 5*((g:Int)-D.floorMin)≤3*(row.b:Int)) (cap : g+1≤row.b)
    (data : FastRecords row D i g L U N P) (first : First row i g) :
    ∃ H, ∀ h≥H, Rules row.b h g L (Group row i) P := by
  have base : Sync.Grid.Base row.b g (Group row i) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,fun _ l => rotates_group hr l _,
      ⟨D.floorMin,L,span,(data.stage N (Nat.le_refl _)).peak⟩,first.2⟩
  obtain ⟨M,upper⟩ := wide base (layers hr hb span cap data first)
  refine ⟨N+M,?_⟩
  intro h l
  have same := data.fixed.same h (by omega)
  refine ⟨upper h (by omega),D.floorMin,U,data.stage h (by omega),?_,fun c => (same c).mpr⟩
  intro c present
  obtain ⟨a,pa,link⟩ := (data.fixed.turn h (by omega)).next c ((same c).mpr present)
  exact ⟨a,(same a).mp pa,link⟩

noncomputable def size (b g L : Nat) (allow : Int → Prop) (h : Nat) :=
  Chain.card (vertex b h g L allow)
noncomputable def lost (b g L : Nat) (allow : Int → Prop) (h : Nat) :=
  (transfer b h g L allow).loss (depth b)

theorem balance (hr : row ∈ Obstruction.rows) (hb : 128≤row.b)
    (span : 5*((g:Int)-D.floorMin)≤3*(row.b:Int)) (cap : g+1≤row.b)
    (data : FastRecords row D i g L U N P) (first : First row i g) :
    ∃ H, Budget (size row.b g L (Group row i)) (lost row.b g L (Group row i)) (period row) H := by
  obtain ⟨H,all⟩ := rules hr hb span cap data first
  exact ⟨H,budget (G:=fun h => transfer row.b h g L (Group row i)) (K:=depth row.b)
    (fun _ l => (all _ l).link (first_size hr data))⟩

end Classification.General.PreFast.FastGraph

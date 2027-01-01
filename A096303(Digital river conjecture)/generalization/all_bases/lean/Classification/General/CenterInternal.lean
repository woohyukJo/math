import Classification.General.CenterJump

/-! Every interior safe point advances to another placed point. Only
a large spatial input can detach from the tested comparison. -/
namespace Classification.General.Center

variable {J : Job} {P u i Z k t : Nat} {x : Nat → Int}

theorem offset_mod (J : Job) (p : Nat) (s : Int) (hb : 2 ≤ J.b) :
    0 ≤ J.res p s ∧ J.res p s < ↑(J.b-1 : Nat) :=
  ⟨Int.emod_nonneg _ (by omega : (↑(J.b-1 : Nat):Int) ≠ 0),
    Int.emod_lt_of_pos _ (by omega : (0:Int) < ↑(J.b-1 : Nat))⟩

variable (d : Path J P u i x)
include d

theorem Path.safe_lower (align : Q J.b ∣ Z)
    (safe : Safe J (J.index i Z) k (↑t-Z) (x t-Z))
    (high : (↑t-Z : Int) ≤ V J.b) : -↑(Q J.b) ≤ x t-Z := by
  by_cases inside : (↑t-Z : Int) < V J.b
  · exact safe.lower inside
  have eq : (↑t-Z : Int) = V J.b := by omega
  have hb := d.base
  have large := Q_big hb
  have entry := (d.at_center d.group (Nat.dvd_add align (Nat.dvd_refl _))).offset.1
  rw [← shifted_offset J i Z] at entry
  have uv : U J.b ≤ V J.b+1 := by unfold U V; omega
  let p := J.index i Z
  obtain ⟨a,b⟩ := offset_mod J p (V J.b) (by omega)
  have bound := (floor_spec (by omega) a b
    ((V J.b:Int)+J.offset (p+Q J.b)-1)).2.1
  apply Int.le_of_not_gt
  intro low
  apply safe.2
  rw [eq,table,Int.sub_self,Int.toNat_zero,frame]
  refine ⟨_, List.mem_cons_self,safe.1,?_⟩
  change _ ≤ floorAt _ _ ((V J.b:Int)+J.offset (p+Q J.b)-1)
  unfold p at *
  omega

theorem Path.interior (point : Point J P u i x t) (site : Site J P Z k t)
    (before : (↑t-Z : Int) < V J.b)
    (safe : Safe J (J.index i Z) k (↑t-Z) (x t-Z)) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  have hb := d.base
  have anchor := site.anchor
  have align := anchor.cell
  have step := d.step _ point.started (site.early d) point.positive
  have width := splitQ J.b
  have clock := site.lower
  have next := site.at_next before
  have tests := (d.at_center d.group align).pass k anchor.lo anchor.hi
  by_cases success : Safe J (J.index i Z) k (↑(t+1 : Nat)-Z) (x (t+1)-Z)
  · have low := d.safe_lower align success next.high
    have pos : 0 ≤ x (t+1) := by
      by_cases zero : Z=0
      · exact d.live _ point.started (by omega) point.positive
      have := Nat.le_of_dvd (by omega : 0 < Z) align
      omega
    exact ⟨t+1,Nat.lt_succ_self _, d.one point pos (site.early d),Z,k,next,success⟩
  have inside : (Z:Int)+Q J.b ≤ x t := by
    apply Int.le_of_not_gt
    intro small
    have rule := anchor.step (by omega) site.low before point.positive
      (safe.lower before) (by omega) step
    have h := safe.step hb d.price anchor.lo anchor.hi (by omega) before (by omega)
      (d.aligned Z point.normal) rule
    exact success (by rwa [show (↑(t+1 : Nat)-Z : Int)=↑t-Z+1 by omega])
  have large := Q_big hb
  by_cases tiny : x (t+1)-Z < -4*↑(Q J.b)
  · exact d.from_above point site inside (by omega) (by omega)
  have bad : holds (table J (J.index i Z) k (↑(t+1 : Nat)-Z)) (x (t+1)-Z) := by
    exact Classical.byContradiction (fun h => success ⟨by omega,h⟩)
  obtain ⟨low,short,_⟩ := unsafe_bound tests next.low next.high bad
  exact d.from_above point site inside low (by omega)

end Classification.General.Center

import Classification.General.FreeTail
import Classification.General.TimePrefix

/-! A missed entrance forces a signed hold after the cut. For all
blocks above two use only the common early coefficient and the
matched-cell launch and wait. Block two uses the short endpoint of
the one-unit delayed launch. -/
namespace Classification.General.Physical

open Launch FiniteEntrance Matched

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {b e d0 h Y x k j t u N I M : Nat} {A : Int} {allow : Int → Prop}

def EndBound (b h U L : Nat) (A : Int) (allow : Int → Prop) : Prop :=
  ∀ X : Nat → Int, Free b h A allow X U (b^h) →
    WaitLevel.Close b 0 h (X U) → 0 ≤ X (b^h-1) →
    ∀ y : Nat, X (b^h) = ↑(b^h : Nat)-1-y →
      2*y ≤ 2*L*b^(h-1) + 3*((b-1)*h)

/-- The clock prefix jQ removes j units in one operation. -/
theorem ordinary_end (kit : Kit b (h-1) I M A allow) (hh : 1 ≤ h)
    (hj : 1 ≤ j) (small : j < b) (high : (Reverse.margin b : Int) ≤ A+↑(b-1 : Nat)) :
    EndBound b h (j*b^(h-1)) j (A+j) allow := by
  intro X run close _ y exit
  have progress := kit.endpoint run (by omega) hj small high (Nat.le_refl _) close
  have cmp := Nat.mul_le_mul_left (b-1) (Nat.sub_le h 1)
  rw [Nat.mul_assoc]
  omega

theorem width_lt (hb : 2 ≤ b) (hh : 1 ≤ h) (small : j < b) :
    j*b^(h-1) < b^h := by
  have := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (n:=h-1) (by omega : 0 < b))
  rwa [← Nat.pow_succ',show (h-1).succ=h by omega] at this

abbrev AllPhases (r : Obstruction.Row) := Projection.RowLabel r (fun _ => True)

theorem reached_or_mark {U L : Nat} (hr : r ∈ Obstruction.rows)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (cut : entryCutoff r.b d0 x D.C < h)
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (hj : j+1 ≤ r.J) (low : beta (j+1)*r.b^(h-1) ≤ U) (top : U < r.b^h)
    (wide : ∀ i < r.groups, L ≤ F.left j i)
    (terminal : EndBound r.b h U L (D.C+↑(j+1)) (AllPhases r))
    (miss : ¬ Entry F e h Y x k N j) :
    ∃ s, BlockMark r.b e h Y x D.C (j+1) s ∧ AfterCut r D e h Y x (j+1) s := by
  have base := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  have prior := row_preceding hr
  obtain ⟨t,u,E⟩ := edge.first_entry (by omega) hx cut (by omega : j+1+2 ≤ r.b)
  obtain ⟨t',u',F'⟩ := edge.first_entry (by omega) hx cut (by omega : j+2 ≤ r.b)
  have tr := edge.block_trace hb (by omega) E F' limit room
  apply Classical.byContradiction
  intro absent
  have quiet : MarksThrough r.b e h Y x (j+1) t u U D.C := by
    intro s mark
    apply Nat.le_of_not_gt
    intro early
    refine absent ⟨s,mark,?_⟩
    intro t₁ u₁ first
    obtain ⟨rfl,rfl⟩ := E.unique first
    exact Nat.lt_of_le_of_lt low early
  apply miss
  rcases E.free_tail edge base (by omega) phase tr top quiet with
    tiny | ⟨X,run,close,last,eq⟩
  · exact F'.accepted (accept_small hb F' (.inl tiny))
  have end' := terminal X run close last u' eq
  have incoming : arrival r k t' < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have le := Nat.mul_le_mul_right (r.b^(h-1)) (Nat.mul_le_mul_left 2 (wide _ incoming))
  exact (accept_iff F').mpr (.inl (Nat.le_trans end' (Nat.add_le_add_right le _)))

theorem all_rotate (r : Obstruction.Row) (U T : Nat) (_ : U ∣ T) :
    ∀ p, AllPhases r p → AllPhases r ((2 : Int)^T*p) := by
  rintro p ⟨s,_,rfl⟩
  refine ⟨T+s,trivial,?_⟩
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^T),Int.natCast_pow,Int.ofNat_two]

theorem high_margin (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D) :
    (Reverse.margin r.b : Int) ≤ D.C + ↑(r.b-1 : Nat) := by
  have h₀ : 0 < r.groups := (Obstruction.row_groups hr).1
  have base := (Obstruction.row_radix hr).1
  have le := GroupTiming.min_le_floor covered h₀
  have top : GroupTiming.localFloor D 0 ≤ D.C := by
    have inside : 0 < D.floor.length := by rw [covered.shape.2.2.1]; exact h₀
    unfold GroupTiming.localFloor
    rw [List.getElem?_eq_getElem inside]
    exact covered.floors _ (List.getElem_mem inside)
  have big := covered.shape.2.2.2.2.2.2.2.2.1
  unfold Reverse.margin
  omega

def maxLeft (r : Obstruction.Row) (D : Requests.Data) (j : Nat) :=
  min (r.b-1) ((r.b : Int)+D.C+j-↑(Reverse.margin r.b)).toNat

theorem maxLeft_spec (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hj : j < r.J) :
    j+1 ≤ maxLeft r D j ∧ maxLeft r D j < r.b ∧
    ↑(Reverse.margin r.b) ≤ D.C + j + ↑(r.b-maxLeft r D j : Nat) := by
  have := high_margin hr covered
  have space := row_preceding hr
  unfold maxLeft
  omega

end Classification.General.Physical

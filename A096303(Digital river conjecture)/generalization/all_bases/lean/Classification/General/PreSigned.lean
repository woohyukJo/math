import Classification.General.PreSmallTail

/-!
At the input clock of the final hold a signed ordinary portion
starts again with nonnegative depth at most the reset allowance.
The price, group and final offset are expressed in the original
physical coordinates.
-/
namespace Classification.General.Physical.Pre

open Chart FiniteEntrance Matched SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {e h Y x k d0 t u t' u' i j s g : Nat}

abbrev atHold (r : Obstruction.Row) (D : Requests.Data) (h j t u s : Nat) :=
  (stateAt r.b h D.C j u (s-(t+1))).clock

theorem signed (hr : r ∈ Obstruction.rows) (edge : BridgeBoundary r.b e d0 h Y D.C)
    (hj : j+2 ≤ r.b) (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) D.C)
    (space : smallWidth r.b h ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) s)
    (tag : GroupAt r e h Y x k D.C (j+1) s i)
    (big : smallWidth r.b h ≤ u') :
    let T := atHold r D h (j+1) t u s
    ∃ X, Launch.Free r.b h (D.C+↑(j+1:Nat)) (Group r (Obstruction.nextGroup r.table i))
      X T (r.b^h) ∧ 0 ≤ X T ∧ X T ≤ (resetHeight r D (j+1) h : Int) ∧
        X (r.b^h) = ↑(r.b^h : Nat)-1-u' := by
  have hb := (Obstruction.row_radix hr).1
  have base : 3 ≤ r.b := by omega
  have fit : j+1 < r.b := hj
  obtain ⟨l,hl,rfl,grp,count⟩ := tag.of_last E tr last
  let T := atHold r D h (j+1) t u (t+1+l)
  have start : T = (stateAt r.b h D.C (j+1) u l).clock := by
    unfold T atHold
    rw [Nat.add_sub_cancel_left]
  have quiet : MarksThrough r.b e h Y x (j+1) t u T D.C :=
    fun v mark => run_clock_mono _ _ _ _ _ (Nat.sub_le_sub_right (last.2 v mark) (t+1))
  have mark := (E.mark_iff fit tr.trace hl).mp last.1
  obtain ⟨_,S,_⟩ := edge.chart base fit
  have reset := S.reset (tr.trace.valid l hl).upper mark
  have later : T+countAt r.b h D.C (j+1) u (t'-t) = l+1 := by
    rw [start,count,← Nat.add_assoc,state_clock]
  have group : preGroup r h k D.C (j+1) t u (t'-t) = Obstruction.nextGroup r.table i := by
    rw [grp,preGroup,preGroup,count]
    change _ = ((k+(t+1)+countAt r.b h D.C (j+1) u l)%r.groups+1)%r.groups
    rw [Nat.mod_add_mod,← Nat.add_assoc (k+(t+1))]
  rcases tr.exit_cases edge base hj space with ⟨full,depth⟩ | tiny
  · have run := E.free_of_count (allow := fun z => z = Obstruction.nextGroup r.table i)
      edge base fit phase full group (E.ordinary_after fit tr.trace quiet)
    refine ⟨_,run,?_,?_,?_⟩
    · change 0 ≤ tailDepth r.b h D.C (j+1) u (t'-t) T
      rw [tailDepth,later]
      exact reset.2.2.1
    · change tailDepth r.b h D.C (j+1) u (t'-t) T ≤ _
      rw [tailDepth,later,resetHeight,Int.ofNat_add]
      exact reset.2.2.2.2
    have eq := state_clock r.b h D.C (j+1) u (t'-t)
    change (stateAt r.b h D.C (j+1) u (t'-t)).clock = r.b^h at full
    rw [full] at eq
    rw [tailDepth,eq]
    exact depth
  exact False.elim (Nat.not_lt.mpr big tiny.2.2)

end Classification.General.Physical.Pre

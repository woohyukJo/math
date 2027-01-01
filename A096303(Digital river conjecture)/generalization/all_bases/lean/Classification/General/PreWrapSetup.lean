import Classification.General.PreWrapTerminal
import Classification.General.PreWrapPrice

/-! Common data for complete words. The cut index and price increment can be chosen after fixing the order. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

structure Setup (b h g : Nat) (allow : Int → Prop) : Prop where
  base : 128≤b
  lo : 6≤g
  hi : 2*g≤b+3
  long : 8≤h
  room : 100*b*h≤b^h
  rot : Rotates (b^h) allow
  stable : ∀ p, allow p → Projection.StableNonzero b p
  grid : Grid.Bounds b h g allow
  uniform : Uniform b h g allow
  stage : ∃ T W, PreNext.Stage b (g+1) allow T W h
  ends : Dichotomy b h g allow

open Physical.Pre (FastRecords)

theorem setups {r : Obstruction.Row} {D : Requests.Data} {P Q : PreTerminal.Mark → Prop}
    (hr : r ∈ Obstruction.rows) (span : 5*((g:Int)-D.floorMin)≤3*(r.b:Int))
    (price : PreTrack.Price r.b g (g+1))
    (words : PreMesh.Words r.b g (Group r i))
    (records : FastRecords r D i g L U N P)
    (first : Physical.Pre.First r i g)
    (table : PreNext.Table r i (g+1) T W M Q) :
    ∃ H, ∀ h≥H, Setup r.b h g (Group r i) := by
  have hb := price.base
  have hi := price.high
  have st := records.stage N (Nat.le_refl _)
  obtain ⟨J,uniform'⟩ := uniform price words (rotates_group hr (by omega) i)
  obtain ⟨H,_,stable⟩ := PreTerminal.stabilize records.stage
  obtain ⟨C,keep⟩ := PreUnitLift.retention price.hb 0 (by decide : 0<4)
  obtain ⟨B,big⟩ := affine_pow price.hb (100*r.b) 0
  have bound : Grid.Base r.b g (Group r i) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,fun _ l => rotates_group hr l _,⟨D.floorMin,L,span,st.peak⟩,first.2⟩
  obtain ⟨E,grid⟩ := bound.all
  refine ⟨J+H+N+M+B+C+E+8,?_⟩
  intro h large
  exact ⟨hb,price.low,hi,by omega,Nat.le_of_lt (big h (by omega)),rotates_group hr (by omega) _,
    fun _ ok => Projection.RowLabel.stable_nonzero ok hr,grid h (by omega),uniform' h (by omega),
    ⟨T,W,table.stages h (by omega)⟩,terminal (records.stage h (by omega))
      (stable h (by omega)) (keep (h+1) (by omega))⟩

structure Frame (b h d g q L : Nat) (allow : Int → Prop) (x : Nat → Nat) : Prop where
  setup : Setup b h g allow
  digit : 3≤d
  range : 4*(b-d+7)>3*(b-1)+16
  top : d<b
  price : 1≤q
  fit : q≤b-d
  width : L+8*b*h≤b^(h+1)
  word : Word b h d g q L allow x
  size : ∀ i≤b^(h+1), x i≤pivot b h d+bill b h

end Classification.General.PreFast.Sync

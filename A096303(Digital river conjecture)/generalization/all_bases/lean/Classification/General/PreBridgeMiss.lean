import Classification.General.PreBridgeEntry

/-! For a miss the order runs through the entire tail of one progression. No exceptional inputs beyond a fixed initial segment are needed. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

theorem miss_tail (hb : 3≤b) (off : Launch b a p c)
    (l : c.lead=0) (g : c.gain=0) (pos : 0<c.miss) :
    ∃ Z : Nat, ∀ v : Nat, Z≤v → Chart.Normal b a ⟨1,v⟩ p → SuccessAt b a 1 v := by
  obtain ⟨H,h⟩ := off
  let e := a-2-↑(inc b (c.miss-1))
  apply tail (e:=e) hb
  refine ⟨H+e.natAbs,?_⟩
  intro k hk
  obtain ⟨d,x,t,cell,ht,pass⟩ := h k (by omega)
  have eq : Cell.rel b k x 1=↑((b-1)*k:Nat)+e := cell.miss ht l g pos
  have := Nat.le_mul_of_pos_left k (by omega : 0<b-1)
  have nz : 0≤Cell.rel b k x 1 := by omega
  refine ⟨(Cell.rel b k x 1).toNat,by omega,?_,fun h => pass _ (by decide) (by omega)⟩
  rw [Int.toNat_of_nonneg nz]
  exact cell.norm (by omega)

open HeightRows

theorem miss_net (hb : 3≤b) (hm : m<b) (off : Launch b a p c)
    (l : c.lead=0) (g : c.gain=0) (pos : 0<c.miss) :
    Net b a p m 1 1 := by
  obtain ⟨Z,pass⟩ := miss_tail hb off l g pos
  intro k hk
  obtain ⟨M,small⟩ := bounded b Z k hk
  refine ⟨0,M,?_⟩
  intro A T j top long
  obtain ⟨xs,len,mem⟩ := small A T j top long
  refine ⟨xs,len,?_⟩
  intro v low high bad
  apply mem v low high
  apply Nat.lt_of_not_ge
  intro large
  apply bad
  intro norm
  refine ⟨v,⟨by omega,by omega,rfl⟩,?_⟩
  intro label n _
  exact pass _ (by omega) ((prefix_phase (by omega) hm).mpr label)

end Classification.General.PreBridge

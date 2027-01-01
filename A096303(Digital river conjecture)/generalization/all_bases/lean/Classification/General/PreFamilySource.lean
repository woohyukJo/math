import Classification.General.PreFamilyReach

/-! Start at the first positive cut, where both allowed initial clocks are already past. The spatial prefix leads by one at every subsequent comparison. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k n l m i j J V K L d w t lo u v R M H s r q a T W S f : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace March

def Early (b g : Nat) (allow : Int → Prop) (k : Nat) :=
  ∀ {p lo x}, allow p → Source b g (k+1) p lo x →
    ∃ t, b^k≤t ∧ t≤(b-1)*b^k+1 ∧ b^(k+2)≤x t

theorem first (hb : 128≤b) (hk : 1≤k) (keep : PreUnitLift.Retain b g 1 (k+1))
    (src : Source b g (k+1) p lo x) : Start b k 1 1 x := by
  obtain ⟨_,time,l,_,run⟩ := src
  have pos := Nat.pow_le_pow_right (by omega : 0<b) hk
  rw [Nat.pow_one] at pos
  have room := Nat.mul_le_mul_right (b^(k+1)) (by omega : 3≤b)
  rw [← Nat.pow_succ'] at room
  have maxT := Nat.pow_le_pow_right (by omega : 0<b) (by omega : k≤k+1+1)
  have cost := keep (lo:=lo) (hi:=b^k) (A:=g) (f:=fun j => (x j:Int))
    (Int.le_refl _) room (by rw [Nat.div_one];omega) (by omega) maxT
    (Int.ofNat_le.mpr l) (by
      intro j lj _ _
      dsimp only
      rw [Int.toNat_ofNat];exact run.step j lj) _ (by omega) (Nat.le_refl _)
  rw [Nat.div_one] at cost
  dsimp only at cost
  rw [Start,z,Nat.one_mul,Nat.add_zero (b^k),show 1+1=2 by rfl]
  omega

theorem from_source (st : PreNext.Stage b a allow T W k) (rate : Track b k (g+1) allow)
    (keep : PreUnitLift.Retain b g 1 (k+1)) : Early b g allow k := by
  intro p lo x ok src
  have hb := st.base
  have hk := st.long
  have pos := Nat.pow_le_pow_right (by omega : 0<b) (by omega : 1≤k)
  rw [Nat.pow_one] at pos
  have l : lo≤1*b^k := by have := src.2.1;omega
  have run := src.2.2.2.2
  have step := reach (i:=1) (j:=b-1) st rate ok (by omega) (by omega) (by omega)
    (run.portion l) (run.phase st.hb l) (first hb (by omega) keep src)
  rw [Nat.one_mul,Nat.sub_add_cancel (by omega : 1≤b),← Nat.pow_succ'] at step
  exact step

theorem early {r : Obstruction.Row} {i : Nat} {P : PreTerminal.Mark → Prop}
    (hr : r ∈ Obstruction.rows) (price : PreTrack.Price r.b g (g+1))
    (mesh : PreMesh.Words r.b g (Group r i))
    (table : PreNext.Table r i (g+1) T W M P) :
    ∃ K, ∀ k≥K, Early r.b g (Group r i) k := by
  obtain ⟨I,track⟩ := tracking price mesh (rotates_group hr (by decide) i)
  obtain ⟨N,keep⟩ := PreUnitLift.retention price.hb (↑g) (by decide : 0<1)
  exact ⟨I+N+M,fun k hk => from_source (table.stages k (by omega))
    (track k (by omega)) (keep (k+1) (by omega))⟩
end March

end Classification.General.PreFast

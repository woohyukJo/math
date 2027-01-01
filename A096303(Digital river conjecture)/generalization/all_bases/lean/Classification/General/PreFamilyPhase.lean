import Classification.General.PreFamilyWords

/-! The four local comparisons preserve the allowed phase group. Their last phase is precisely the prescribed terminal residue. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

theorem mul_mod (hb : 2≤b) (m v : Nat) :
    (↑(b-1:Nat):Int) ∣ ↑(m*b^v:Nat)-(m:Int) := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,
    ← digits_mod hb,digits_shift hb,digits_mod hb]

namespace Sheet
variable (z : Sheet b h d g C V k x)
include z

theorem tag (q4 : q≤3) (small : i≤b^(h+1)) :
    Chart.phase ↑(g+(d+q):Nat) ⟨i,block b h d k x q i⟩%↑(b-1) =
      Chart.phase g ⟨start b h k q+i,x (start b h k q+i)⟩%↑(b-1) := by
  have hb : 2≤b := by have := z.room.base;omega
  have digit := z.room.top
  have origin := (z.room.origin z.ord q4).1
  have width := (z.inside q4 small).2.2.1
  have D := Int.dvd_add (Int.dvd_sub (mul_mod hb (b-d) (h+1)) (mul_mod hb 1 (k+1)))
    (Int.dvd_sub (mul_mod hb 1 k) (mul_mod hb (q+1) (h+1)))
  have sum := Int.dvd_add D (Int.dvd_refl (↑(b-1:Nat):Int))
  rw [Nat.one_mul,Nat.one_mul] at sum
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have eq : Chart.phase ↑(g+(d+q):Nat) ⟨i,block b h d k x q i⟩ -
      Chart.phase g ⟨start b h k q+i,x (start b h k q+i)⟩ =
      (↑(pivot b h d)-(↑(b-d:Nat):Int)-(↑(b^(k+1):Nat)-↑(1:Nat))+
        (↑(b^k:Nat)-↑(1:Nat)-(↑((q+1)*b^(h+1):Nat)-↑(q+1:Nat))))+↑(b-1:Nat) := by
    simp only [Chart.phase]
    omega
  rw [eq]
  exact sum

theorem past (q4 : q≤3) (f : Final b g allow π k lo x) : lo≤start b h k q := by
  obtain ⟨_,_,_,_,short,_⟩ := f
  have := z.room.origin z.ord q4
  have := z.room.long z.ord
  have := Nat.mul_le_mul_right (b^(h+1)) (by omega : q+1≤4)
  have := Nat.pow_pos (n:=h+1) (by have := z.room.base;omega : 0<b)
  omega

theorem word (q4 : q≤3) (f : Final b g allow π k lo x) (rot : Rotates (b^(h+1)) allow) :
    Word b h d g (d+q) (floor b h d k) allow (block b h d k x q) := by
  have live := z.past q4 f
  obtain ⟨p,ok,_,_,_,_,_,run⟩ := f
  obtain ⟨_,div,_,_⟩ := z.room.origin z.ord q4
  refine ⟨fun i hi => z.move q4 hi,_,rot _ div p ok,?_⟩
  intro i _ hi
  have norm := (run.advance (by have := z.room.base;omega)
    (by omega : lo≤start b h k q+i)).initial
  unfold Chart.Normal at norm ⊢
  rw [z.tag q4 hi,norm]
  dsimp only
  rw [← Int.mul_assoc,← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,
    ← Int.natCast_pow,← Int.ofNat_mul,← Nat.pow_add,Nat.add_comm i]

theorem final (f : Final b g allow π k lo x) :
    Chart.phase (g+(d+0):Nat) ⟨b^(h+1),block b h d k x 0 (b^(h+1))⟩%↑(b-1)
      =π%↑(b-1) := by
  have live := z.past (by decide : 0≤3) f
  have eq := (z.room.origin z.ord (by decide : 0≤3)).1
  rw [Nat.one_mul] at eq
  obtain ⟨p,ok,tag,_,_,_,_,run⟩ := f
  rw [z.tag (by decide) (Nat.le_refl _),eq]
  exact ((run.advance (by have := z.room.base;omega) (by omega : lo≤b^k)).initial).trans tag
end Sheet
end Sync

end Classification.General.PreFast

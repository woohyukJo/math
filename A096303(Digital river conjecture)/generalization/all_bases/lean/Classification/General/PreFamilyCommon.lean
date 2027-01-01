import Classification.General.PreFamilySeries

/-! Agreement at the end of four complete words gives the prescribed affine family, simultaneously over the whole interval of orders. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def Agree (b h d g C : Nat) (allow : Int → Prop) (π : Int) :=
  ∀ {L f}, Series b h d g L allow π f →
    let W := f 0 (b^(h+1))
    W≤b^h+C*(h+1) ∧ b^h≤W+C*(h+1) ∧
      ∀ {S u}, Series b h d g S allow π u → u 0 (b^(h+1))=W

def Choices (b g : Nat) (allow : Int → Prop) :=
  ∃ C N, ∀ V≥N, ∀ π, allow π → ∃ h d,
    8≤h ∧ Room b h d g C V ∧ Agree b h d g C allow π

theorem Sheet.out (z : Sheet b h d g C V k x) :
    x (b^k)+pivot b h d=b^(k+1)+block b h d k x 0 (b^(h+1)) := by
  have eq := (z.room.origin z.ord (by decide : 0≤3)).1
  rw [Nat.one_mul] at eq
  simpa only [eq] using (z.inside (by decide : 0≤3) (Nat.le_refl _)).2.2.1

theorem common (a : Room b h d g C V) (deep : 8≤h)
    (rot : Rotates (b^(h+1)) allow)
    (law : Agree b h d g C allow π)
    (readable : ∀ {k lo x}, Orders b (centre b h d) V k →
      Final b g allow π k lo x → Sheet b h d g C V k x) :
    Common b g allow π (centre b h d) V := by
  intro k lo x ord f
  have z := readable ord f
  obtain ⟨low,high,all⟩ := law (z.series deep f rot)
  let w := block b h d k x 0 (b^(h+1))
  have small : w<pivot b h d := by
    have := a.pivot_bounds
    have := a.limits
    have := a.base
    have := Nat.le_mul_of_pos_left V (by omega : 0<b)
    unfold w;omega
  have live := z.past (by decide : 0≤3) f
  have time := a.origin ord (by decide : 0≤3)
  have eq : pivot b h d-1-w+1+w=pivot b h d := by omega
  refine ⟨pivot b h d-1-w,by omega,?_,a.close eq low high,?_⟩
  · have := z.out
    unfold Deficit w at *
    omega
  intro j t y hj run
  have zy := readable hj run
  have live' := zy.past (by decide : 0≤3) run
  have time' := a.origin hj (by decide : 0≤3)
  have same := all (zy.series deep run rot)
  have := zy.out
  refine ⟨by omega,?_⟩
  unfold Deficit w at *
  omega

theorem to_families (hb : 128≤b) (rot : ∀ j, 8≤j → Rotates (b^j) allow)
    (readable : ∃ H, ∀ k≥H, ∀ {π lo x}, Final b g allow π k lo x →
      Tail b g k (divisor b) L x) (good : Choices b g allow) :
    Families b g allow := by
  obtain ⟨C,N,choose⟩ := good
  obtain ⟨H,get⟩ := readable
  apply families (by omega)
  refine ⟨N+H+size b L,?_⟩
  intro V large π ok
  obtain ⟨h,d,deep,a,same⟩ := choose V (by omega) π ok
  refine ⟨_,a.large,common a deep (rot _ (by omega)) same ?_⟩
  intro k lo x ord f
  have := a.kbig ord
  exact a.sheet ord (by omega) (by omega) (get k (by omega) f)
end Sync

end Classification.General.PreFast

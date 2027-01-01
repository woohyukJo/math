import Classification.General.PreWrapStrict
import Classification.General.PreFamilySeries
import Classification.General.PreWrapLower

/-! A high input gives a strict upper bound for the first hit clock. The digit identity need only hold while the excess is nonnegative. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

theorem raised {A : Int} (hb : 128≤b) (HH : 6≤h)
    (stable : Projection.StableNonzero b p)
    (hq : 1≤q) (less : q<b) (width : m+q≤b)
    (cost' : Strict.Range b (A+m))
    (init : m*b^(h+1)≤x 0) (path : ExactPortion b A 0 (q*b^h) x)
    (ph : PortionPhase b A 0 (q*b^h) x p) :
    ∃ t<q*b^h, (m+q)*b^(h+1)≤x t := by
  apply Classical.byContradiction
  intro miss
  let z := fun t => (x t:Int)-↑(m*b^(h+1):Nat)
  have small (t : Nat) (l : t<q*b^h) : x t<(m+q)*b^(h+1) :=
    Nat.lt_of_not_ge (fun bad => miss ⟨t,l,bad⟩)
  have live : 0≤z 0 := by unfold z;omega
  have seg (t : Nat) (lt : t<q*b^h) (pos : 0≤z t) :
      z (t+1)=Chart.positive b (A+m) t (z t).toNat := by
    have le := Nat.mul_le_mul_right (b^(h+1)) width
    rw [← Nat.pow_succ',show (h+1).succ=h+2 by rfl] at le
    have old := path t (Nat.zero_le _) lt
    have under := small t lt
    unfold z at *
    have dig := PreTerminal.remove (by omega : 2≤b) (q:=m) (k:=h+1)
      (by omega : m*b^(h+1)≤x t) (by omega : x t<b^(h+2))
    rw [Chart.positive,dig] at old
    rw [Chart.positive,show ((x t:Int)-↑(m*b^(h+1):Nat)).toNat=x t-m*b^(h+1) by omega]
    omega
  have tag (t : Nat) (lt : t<q*b^h) : Chart.Normal b (A+m) ⟨t,z t⟩ p := by
    have norm := ph t (Nat.zero_le _) (Nat.le_of_lt lt)
    unfold Chart.Normal at norm ⊢
    dsimp only at norm ⊢
    rw [← norm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    rw [show Chart.phase (A+m) ⟨t,z t⟩-Chart.phase A ⟨t,↑(x t)⟩=
      -(↑(m*b^(h+1):Nat)-(m:Int)) by simp only [Chart.phase,z];omega]
    exact Int.dvd_neg.mpr (mul_mod (by omega) m (h+1))
  obtain ⟨t,lt,hit⟩ := Strict.reach (n:=h+1) cost' (by omega) hq less stable live seg tag
  apply miss
  refine ⟨t,lt,?_⟩
  rw [Nat.add_mul]
  unfold z at hit;omega

theorem Word.high (w : Word b h d g q L allow x) (hb : 128≤b) (hh : 6≤h)
    (stable : ∀ p, allow p → Projection.StableNonzero b p)
    (band : Strict.Range b ((↑(g+q:Nat):Int)+↑(b-d-(q-1):Nat)))
    (pos : 2≤q) (top : q≤b-d) (hd : d≥1)
    (init : (b-d-(q-1))*b^(h+1)≤x 0) :
    ∃ t<(q-1)*b^h, pivot b h d≤x t := by
  apply Classical.byContradiction
  intro none
  have le : (q-1)*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,ok,ph⟩ := w.phase
  have seg := w.ordinary (lo:=0) le
    (fun t _ l => Nat.lt_of_not_ge (fun hit => none ⟨t,l,hit⟩))
  have hit := raised hb hh (stable p ok) (by omega : 1≤q-1)
    (by omega) (by omega : b-d-(q-1)+(q-1)≤b) band init seg
    (ph.restrict (Nat.le_refl _) le)
  rw [Nat.sub_add_cancel (by omega : q-1≤b-d)] at hit
  exact none hit

end Classification.General.PreFast.Sync

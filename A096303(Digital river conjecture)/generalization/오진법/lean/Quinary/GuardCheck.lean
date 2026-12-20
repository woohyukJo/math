import Quinary.Return
import Quinary.Maximum
namespace Quinary
open Base

def upper (x : Nat) := if x < 125 then lowMax x else high x

theorem upperSpec {x y : Nat} (hx : x ≤ y) (hy : y < 390625) : F x ≤ upper y := by
  unfold upper
  split
  · exact lowMaxSpec hx (by omega)
  exact highSpec hx hy

def hint (mask j : Nat) := (mask >>> (12*j))%4096

def goodStep (a b mask j : Nat) :=
  decide (hint mask j ≤ 12*a) &&
    decide (2 + hint mask j + ds j ≥ 4*b) &&
    (decide (j+1 ≥ 4*b) || decide (upper (hint mask (j+1)-1) ≤ hint mask j+ds j))

theorem fromHint (a b mask u w : Nat)
    (ok : allN (goodStep a b mask) (4*b) = true)
    (hb : 12*a ≤ 390624) (hwidth : ∀ j<4*b, hint mask j ≤ 5^a)
    (h1 : upper (hint mask 0-1)+1 ≤ 4*a+u)
    (h2 : 0 < u → 2 ≤ a ∧ u < 5^a ∧ upper (u-1)+2 ≤ 4*a+w)
    (h3 : 0 < w → w < 5^a ∧ upper (w-1)+6 ≤ 4*a)
    (hu : u < 390625) (hw : w < 390625)
    (k : Nat) (lo : a ≤ k) (hi : k ≤ b) : ∃ f, Guard k f := by
  have pow : 5^a ≤ 5^k := Nat.pow_le_pow_right (by decide) lo
  have g (j : Nat) (hj : j < 4*b) := allN_spec ok j hj
  simp only [goodStep,Bool.and_eq_true,Bool.or_eq_true,ds_eq,decide_eq_true_eq] at g
  refine ⟨hint mask,fun j hj => Nat.le_trans (hwidth j (by omega)) pow,?_,?_,?_⟩
  · intro j hj
    have := g j (by omega)
    omega
  · intro j hj x hx
    have := g (j+1) (by omega)
    have t := g j (by omega)
    have r := upperSpec (y := hint mask (j+1)-1) (x := x) (by omega) (by omega)
    omega
  · intro x hx e
    have b0 := (Nat.mod_lt (mask >>> (12*0)) (by decide : 0 < 4096))
    change hint mask 0 < 4096 at b0
    have t := upperSpec (x := x) (y := hint mask 0-1) (by omega) (by omega)
    have h := h2 (by omega)
    dsimp only
    refine ⟨by omega,by omega,?_⟩
    intro e'
    have r := upperSpec (x := F x-4*k) (y := u-1) (by omega) (by omega)
    have l := h3 (by omega)
    have d := upperSpec (x := F (F x-4*k)+1-4*k) (y := w-1) (by omega) (by omega)
    omega

theorem shortWidth (m a b : Nat) (h : allN (fun j => decide (hint m j ≤ 5^a)) (4*b) = true) :
    ∀ j<4*b, hint m j ≤ 5^a := fun j hj => of_decide_eq_true (allN_spec h j hj)

theorem longWidth (m a b : Nat) (h : 6 ≤ a) : ∀ j<4*b, hint m j ≤ 5^a := by
  intro j _
  have := Nat.mod_lt (m >>> (12*j)) (by decide : 0<4096)
  have p : 5^6 ≤ 5^a := Nat.pow_le_pow_right (by decide) h
  unfold hint
  omega

end Quinary

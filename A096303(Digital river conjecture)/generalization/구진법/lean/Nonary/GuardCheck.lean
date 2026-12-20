import Nonary.Return
import Nonary.Maximum
namespace Nonary
open Base

def upper (x : Nat) := if x < 81 then lowMax x else high x

theorem upperSpec {x y : Nat} (hx : x ≤ y) (hy : y < 43046721) : F x ≤ upper y := by
  unfold upper
  split
  · exact lowMaxSpec hx (by omega)
  exact highSpec hx hy

def hint (mask j : Nat) := (mask >>> (13*j))%8192
theorem hintLt (m i : Nat) : hint m i < 8192 := Nat.mod_lt _ (by decide)

def goodStep (b mask j : Nat) :=
  decide (2+hint mask j+ds j ≥ 8*b) &&
    (decide (j+1 ≥ 8*b) || decide (upper (hint mask (j+1)-1) ≤ hint mask j+ds j))

def valid (a b mask : Nat) :=
  allN (fun i => allN (fun j =>
    decide (hint mask (8*i+j) ≤ 9^a) && goodStep b mask (8*i+j)) 8) b

theorem fromHint (a b m g : Nat)
    (ok : valid a b m = true) (h0 : hint m 0 ≤ hint g 0) (h6 : hint g 6 ≤ 1)
    (post : allN (fun j => decide (hint g j+8 ≤ 9^a) &&
      decide (upper (hint g j-1)+1+j ≤ 8*a+hint g (j+1))) 6 = true)
    (k : Nat) (lo : a ≤ k) (hi : k ≤ b) : ∃ f, Guard k f := by
  have p : 9^a ≤ 9^k := Nat.pow_le_pow_right (by decide) lo
  have h (j : Nat) (hj : j<8*k) :
      hint m j ≤ 9^k ∧ 8*k ≤ hint m j+2+s j ∧
        (8*b ≤ j+1 ∨ upper (hint m (j+1)-1) ≤ hint m j + s j) := by
    have t := allN_spec (allN_spec ok (j/8) (by omega)) (j%8) (by omega)
    rw [show 8*(j/8)+j%8=j by omega] at t
    simp only [goodStep,ds_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
    omega
  refine ⟨hint m,fun j hj => (h _ hj).1,fun j hj => (h _ hj).2.1,?_,hint g,h0,h6,?_⟩
  · intro j hj x hx
    have := hintLt m (j+1)
    have q := upperSpec (x := x) (y := hint m (j+1)-1) (by omega) (by omega)
    have := h j (by omega)
    omega
  intro j hj
  have t := allN_spec post j hj
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨by omega,?_⟩
  intro x hx
  have := hintLt g j
  have q := upperSpec (x := x) (y := hint g j-1) (by omega) (by omega)
  omega
end Nonary

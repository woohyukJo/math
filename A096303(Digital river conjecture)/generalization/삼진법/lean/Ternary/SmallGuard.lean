import Ternary.Carry
import Ternary.Kernel

namespace Ternary
open Base

def hint (mask j : Nat) := (mask >>> (10*j))%1024

def goodStep (b mask j : Nat) : Bool :=
  decide (hint mask j ≤ 3 * b) &&
  decide (2*b ≤ hint mask j + 2 + ds j) &&
  (decide (2*b ≤ j+1) ||
    allN (fun d =>
      let x := hint mask (j+1)-1-d
      decide (x + ds x ≤ hint mask j + ds j)) 15)

def goodEnd (a mask u : Nat) : Bool :=
  allN (fun x => decide (x + ds x + 1 ≤ 2*a + u)) (hint mask 0) &&
  allN (fun x => decide (x + ds x + 4 ≤ 2*a)) u

theorem fromHint (a b mask u : Nat) (h : allN (goodStep b mask) (2*b) = true)
    (he : goodEnd a mask u = true) (ha : 3*b ≤ 3^a) (hb : 3*b ≤ 2187)
    (hu : u ≤ 3^a) (k : Nat) (lo : a ≤ k) (hi : k ≤ b) : ∃ f, Guard k f := by
  have w : 3^a ≤ 3^k := Nat.pow_le_pow_right (by decide) lo
  have ok (j : Nat) (hj : j < 2*b) := allN_spec h j hj
  simp only [goodStep,Bool.and_eq_true,decide_eq_true_eq,ds_eq] at ok
  refine ⟨hint mask, fun j hj => ?_,fun j hj => ?_,?_,?_⟩
  · have := (ok j (by omega)).1.1
    omega
  · have := (ok j (by omega)).1.2
    omega
  · intro j hj x hx
    have hm := (ok (j+1) (by omega)).1.1
    have ht := (ok j (by omega)).2
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ht
    have hs := ht.resolve_left (by omega)

    have t := allN_spec hs 0 (by decide)
    simp only [Nat.sub_zero,decide_eq_true_eq] at t
    unfold F
    by_cases hl : hint mask (j+1)-1-x < 15
    · have hx' := allN_spec hs _ hl
      simpa only [show hint mask (j+1)-1-(hint mask (j+1)-1-x) = x by omega,
        decide_eq_true_eq] using hx'
    have := s_le_of_lt_pow 7 x (by change x < 2187; omega)
    omega
  · intro x hx hx'
    simp only [goodEnd,Bool.and_eq_true,ds_eq] at he
    have e := allN_spec he.1 _ hx
    simp only [decide_eq_true_eq] at e
    unfold F at *
    have t := allN_spec he.2 (x+s x-2*k) (by omega)
    simp only [decide_eq_true_eq] at t
    omega

end Ternary

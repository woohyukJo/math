import Quaternary.Stride.Signed
import Quaternary.Kernel
namespace Quaternary.Stride.Base
open Quaternary.Base

/-- State x encodes the signed coordinate x−374. -/
def tick (i x : Nat) :=
  (if 374 ≤ x then x + ds (x-374) else x + 749 - ds (373-x)) - ds (2*i)

def decode (x : Nat) : Int := (x : Int) - 374

theorem tick_eq (i x : Nat) (hi : i < 16384) :
    decode (tick i x) = update 749 0 i (decode x) := by
  have b := rhoSmall 7 i hi
  have c := s_le_self (373-x)
  unfold decode tick update rho at *
  simp only [ds_eq, Nat.add_zero]
  by_cases h : 374 ≤ x
  · rw [if_pos h,if_pos (by omega), show ((x:Int)-374).toNat = x-374 by omega]
    omega
  · rw [if_neg h,if_neg (by omega), show (-1-((x:Int)-374)).toNat = 373-x by omega]
    omega

def walk (a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => walk a n (tick (a+n) x)

theorem walk_eq (a n x : Nat) (h : a+n ≤ 16384) :
    decode (walk a n x) = run 749 0 a n (decode x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih _ (by omega), tick_eq _ _ (by omega), run]

def good (t x : Nat) := run 749 0 0 t (decode x) = run 749 0 0 10354 735

theorem chain (a n x : Nat) (h : a+n ≤ 16384) (g : good a (walk a n x)) :
    good (a+n) x := by
  unfold good at *
  rw [splitRun, Nat.zero_add, ← walk_eq a n x h]
  exact g

/-- 0 denotes the initial phase and 1 the single target. Any other numeral is a bit set. -/
def has (mask x : Nat) : Bool :=
  if mask = 0 then (x%3 == 2) else if mask = 1 then (x == 1109) else (mask >>> x) % 2 == 1

def cert (t mask : Nat) := ∀ x < 1496, has mask x = true → good t x

def test (a n src dst x : Nat) : Bool :=
  decide (1496 ≤ x) || !has src x || (decide (walk a n x < 1496) && has dst (walk a n x))

def check (a n src dst : Nat) :=
  allN (fun i => allN (fun j => test a n src dst (i*81+j)) 81) 20

theorem check_sound {a n src dst : Nat} (h : check a n src dst = true)
    (bound : a+n ≤ 16384) (hc : cert a dst) : cert (a+n) src := by
  intro x hx hx'
  have t := allN_spec (allN_spec h (x/81) (by omega)) (x%81) (by omega)
  simp only [show x/81*81 + x%81 = x by omega,test,hx',show decide (1496 ≤ x) = false by simp [Nat.not_le.mpr hx],Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  exact chain _ _ _ bound (hc _ t.1 t.2)

theorem finish : cert 10354 1 := by
  intro x _ h
  simp [has] at h
  subst x
  rfl

end Quaternary.Stride.Base

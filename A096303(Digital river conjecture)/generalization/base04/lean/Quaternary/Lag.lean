import Quaternary.Sets
namespace Quaternary
open Base

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i ≤ 4^k, y i < i
  inside : ∀ i < 4^k, 0 ≤ y i → y (i+1)+s i = (F (y i).toNat : Int)+1
  enter : ∀ i < 4^k, y i < 0 → y (i+1)+s i ≤ 3*(k:Int)-1

def lowRange (i : Nat) := min i (18-ds (i-1))
def admitted (i m x : Nat) := decide (x < lowRange i) || hasVal x 8 m

def lagTest (i m t : Nat) : Bool :=
  let step := fun x =>
    let a := x+ds x+1
    decide (a < ds i) || decide (i < a-ds i) || admitted (i+1) t (a-ds i)
  allN step (lowRange i) && checkVals step 8 m

def LagState (y : Nat → Int) (i m : Nat) :=
  0 ≤ y i → admitted i m (y i).toNat = true

theorem lagTest_ok {i m t : Nat} {y : Nat → Int} (lag : Lag 6 y) (hi : i<4096)
    (test : lagTest i m t = true) (h : LagState y i m) : LagState y (i+1) t := by
  intro hn
  have lo := lag.below (i+1) hi
  by_cases nonneg : 0 ≤ y i
  · have e := lag.inside i hi nonneg
    unfold F at e
    have a := h nonneg
    simp only [admitted,Bool.or_eq_true,decide_eq_true_eq] at a
    simp only [lagTest,Bool.and_eq_true] at test
    have r : (decide ((y i).toNat+ds (y i).toNat+1 < ds i) ||
        decide (i < (y i).toNat+ds (y i).toNat+1-ds i) ||
        admitted (i+1) t ((y i).toNat+ds (y i).toNat+1-ds i)) = true := by
      rcases a with b|b
      · exact allN_spec test.1 _ b
      exact checkVals_ok test.2 b
    simp only [Bool.or_eq_true,decide_eq_true_eq,ds_eq] at r
    rw [show (y (i+1)).toNat=(y i).toNat+s (y i).toNat+1-s i by omega]
    exact r.resolve_left (by omega)
  have b := lag.enter i hi (by omega)
  simp only [admitted,lowRange,ds_eq,Nat.add_sub_cancel,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem lagPiece (a m t code : Nat) (ha : a+64 ≤ 4096)
    (l : unpack 8 code 0=m) (r : unpack 8 code 64=t)
    (test : allN (fun i => lagTest (a+i) (unpack 8 code i) (unpack 8 code (i+1))) 64 = true)
    {y : Nat → Int} (lag : Lag 6 y) (init : LagState y a m) : LagState y (a+64) t := by
  have h (i : Nat) (hi : i ≤ 64) : LagState y (a+i) (unpack 8 code i) := by
    induction i with
    | zero => rw [l];exact init
    | succ i ih =>
      rw [← Nat.add_assoc]
      exact lagTest_ok lag (by omega) (allN_spec test i hi) (ih (by omega))
  rw [← r]
  exact h 64 (by omega)

end Quaternary

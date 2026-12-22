import Ternary.Descent

namespace Ternary.Base

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => if x = 0 then 0 else x%3 + digits m (x/3)

theorem digits_eq (m x : Nat) (h : x < 3^m) : digits m x = s x := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simp at h; omega
    simp [this, digits, s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [digits]
    split
    · subst x; exact s_zero.symm
    · rw [ih (x/3) (by omega),s_eq x]; omega

def slow (x : Nat) := digits (x+1) x

theorem slow_eq (x : Nat) : slow x = s x := by
  apply digits_eq
  have := grows x
  rw [Nat.pow_succ]
  omega

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allN p n

theorem allN_spec {p : Nat → Bool} {n : Nat} (h : allN p n = true) :
    ∀ x < n, p x = true := by
  induction n with
  | zero => intro; omega
  | succ n ih =>
    simp only [allN,Bool.and_eq_true] at h
    intro x hx
    by_cases he : x = n
    · exact he.symm ▸ h.1
    exact ih h.2 x (by omega)

/-- 243 four-bit digit sums, checked independently by reduction. -/
def low (x : Nat) := Nat.shiftRight 26435095792202110488280506261633034464053443530870780982888503326557967144716646148480413510883083557803404524090090207591076968512863224979615427482821675813787606496103386071822925266745096815714719996196062999603283438999790500298875842350466195919944901355220593453894093167320108838818320 (4*x) % 16
def ds (x : Nat) := if 59049 ≤ x then slow x else low (x/243) + low (x%243)

set_option maxRecDepth 2000 in
theorem low_spec : allN (fun x => low x == slow x) 243 = true := by decide +kernel

theorem low_eq (x : Nat) (hx : x < 243) : low x = s x := by
  exact (eq_of_beq (allN_spec low_spec x hx)).trans (slow_eq x)

theorem ds_eq (x : Nat) : ds x = s x := by
  unfold ds
  split
  · exact slow_eq x
  · rw [low_eq _ (by omega),low_eq _ (by omega)]
    have h := s_prefix (x/243) 5 (x%243) (by change x%243 < 243; omega)
    rw [show 3^5 = 243 by decide, show x/243*243+x%243=x by omega] at h
    exact h.symm
/-- State x encodes the signed coordinate x−1094. -/
def tick (i x : Nat) :=
  (if 1094 ≤ x then x + ds (x-1094) else x + 2187 - ds (1093-x)) - ds i

def decode (x : Nat) : Int := (x : Int) - 1094

theorem tick_eq (i x : Nat) (hi : i < 19683) :
    decode (tick i x) = update 2187 0 i (decode x) := by
  have b := s_le_of_lt_pow 9 i hi
  have c := s_le_self (1093-x)
  unfold decode tick update
  simp only [ds_eq, Nat.add_zero]
  by_cases h : 1094 ≤ x
  · rw [if_pos h,if_pos (by omega), show ((x:Int)-1094).toNat = x-1094 by omega]
    omega
  · rw [if_neg h,if_neg (by omega), show (-1-((x:Int)-1094)).toNat = 1093-x by omega]
    omega

def walk (a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => walk a n (tick (a+n) x)

theorem walk_eq (a n x : Nat) (h : a+n ≤ 19683) :
    decode (walk a n x) = run 2187 0 a n (decode x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih _ (by omega), tick_eq _ _ (by omega), run]

def good (t x : Nat) := run 2187 0 0 t (decode x) = run 2187 0 0 6522 2068

theorem chain (a n x : Nat) (h : a+n ≤ 19683) (g : good a (walk a n x)) :
    good (a+n) x := by
  unfold good at *
  rw [splitRun, Nat.zero_add, ← walk_eq a n x h]
  exact g

/-- 0 denotes all states and 1 the target. Any other numeral is a bit set. -/
def has (mask x : Nat) : Bool :=
  if mask = 0 then true else if mask = 1 then x == 3162 else (mask >>> x) % 2 == 1

def cert (t mask : Nat) := ∀ x < 7731, has mask x = true → good t x

def test (a n src dst x : Nat) : Bool :=
  decide (7731 ≤ x) || !has src x || (decide (walk a n x < 7731) && has dst (walk a n x))

def check (a n src dst : Nat) :=
  allN (fun i => allN (fun j => test a n src dst (i*81+j)) 81) 96

theorem check_sound {a n src dst : Nat} (h : check a n src dst = true)
    (bound : a+n ≤ 19683) (hc : cert a dst) : cert (a+n) src := by
  intro x hx hx'
  have t := allN_spec (allN_spec h (x/81) (by omega)) (x%81) (by omega)
  simp only [show x/81*81 + x%81 = x by omega,test,hx',show decide (7731 ≤ x) = false by simp [Nat.not_le.mpr hx],Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  exact chain _ _ _ bound (hc _ t.1 t.2)

theorem finish : cert 6522 1 := by
  intro x _ h
  simp [has] at h
  subst x
  rfl

end Ternary.Base

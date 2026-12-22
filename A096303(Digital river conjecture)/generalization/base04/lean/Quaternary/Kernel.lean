import Quaternary.Descent

namespace Quaternary.Base

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => if x = 0 then 0 else x%4 + digits m (x/4)

theorem digits_eq (m x : Nat) (h : x < 4^m) : digits m x = s x := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simp at h; omega
    simp [this, digits, s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [digits]
    split
    · subst x; exact s_zero.symm
    · rw [ih (x/4) (by omega),s_eq x]; omega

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

/-- 256 four-bit digit sums, checked independently by reduction. -/
def low (x : Nat) := Nat.shiftRight 143017024683157966981764839784281469669422526303641098961816476270883588938621050502273322322917605268424929932918001810887466524755656033429700284606747876905408925751853232365584149208256703937086052591338096615468083583363657646723880051216734791028308996617837880399655884323248773195373840631237689029136 (4*x) % 16
def ds (x : Nat) := if 65536 ≤ x then slow x else low (x/256) + low (x%256)

set_option maxRecDepth 2000 in
theorem low_spec : allN (fun x => low x == slow x) 256 = true := by decide +kernel

theorem low_eq (x : Nat) (hx : x < 256) : low x = s x := by
  exact (eq_of_beq (allN_spec low_spec x hx)).trans (slow_eq x)

theorem ds_eq (x : Nat) : ds x = s x := by
  unfold ds
  split
  · exact slow_eq x
  · rw [low_eq _ (by omega),low_eq _ (by omega)]
    have h := s_prefix (x/256) 4 (x%256) (by change x%256 < 256; omega)
    rw [show 4^4 = 256 by decide, show x/256*256+x%256=x by omega] at h
    exact h.symm
/-- State x encodes the signed coordinate x−374. -/
def tick (i x : Nat) :=
  (if 374 ≤ x then x + ds (x-374) else x + 749 - ds (373-x)) - ds i

def decode (x : Nat) : Int := (x : Int) - 374

theorem tick_eq (i x : Nat) (hi : i < 16384) :
    decode (tick i x) = update 749 0 i (decode x) := by
  have b := s_le_of_lt_pow 7 i hi
  have c := s_le_self (373-x)
  unfold decode tick update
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

def target (i : Nat) : Int := if i=0 then 314 else if i=1 then 492 else 511

def good (t x : Nat) := ∃ j<3, run 749 0 0 t (decode x) = run 749 0 0 9871 (target j)

theorem chain (a n x : Nat) (h : a+n ≤ 16384) (g : good a (walk a n x)) :
    good (a+n) x := by
  unfold good at *
  rw [splitRun, Nat.zero_add, ← walk_eq a n x h]
  exact g

/-- 0 denotes all initial states and 1 the three targets. Any other numeral is a bit set. -/
def has (mask x : Nat) : Bool :=
  if mask = 0 then true else if mask = 1 then (x == 688 || x == 866 || x == 885) else (mask >>> x) % 2 == 1

def cert (t mask : Nat) := ∀ x < 1563, has mask x = true → good t x

def test (a n src dst x : Nat) : Bool :=
  decide (1563 ≤ x) || !has src x || (decide (walk a n x < 1563) && has dst (walk a n x))

def check (a n src dst : Nat) :=
  allN (fun i => allN (fun j => test a n src dst (i*81+j)) 81) 20

theorem check_sound {a n src dst : Nat} (h : check a n src dst = true)
    (bound : a+n ≤ 16384) (hc : cert a dst) : cert (a+n) src := by
  intro x hx hx'
  have t := allN_spec (allN_spec h (x/81) (by omega)) (x%81) (by omega)
  simp only [show x/81*81 + x%81 = x by omega,test,hx',show decide (1563 ≤ x) = false by simp [Nat.not_le.mpr hx],Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  exact chain _ _ _ bound (hc _ t.1 t.2)

theorem finish : cert 9871 1 := by
  intro x _ h
  simp [has] at h
  rcases h with (h|h)|h
  · subst x; exact ⟨0,by decide,rfl⟩
  · subst x; exact ⟨1,by decide,rfl⟩
  subst x; exact ⟨2,by decide,rfl⟩

end Quaternary.Base

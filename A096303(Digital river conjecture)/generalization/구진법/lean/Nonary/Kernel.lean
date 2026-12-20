import Nonary.Descent

namespace Nonary.Base

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => if x = 0 then 0 else x%9 + digits m (x/9)

theorem digits_eq (m x : Nat) (h : x < 9^m) : digits m x = s x := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simp at h; omega
    simp [this, digits, s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [digits]
    split
    · subst x; exact s_zero.symm
    · rw [ih (x/9) (by omega),s_eq x]; omega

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

/-- 729 five-bit digit sums, checked independently by reduction. -/
def low (x : Nat) := Nat.shiftRight 138867181600405487358403109144317872388608519762488252955665550395100043007087643249599988887430689110854868861972416341956791771549394460918479585164509526549377996139001627245316472673127277105936236376223350564257602031165890485602415732344967202154853837275785070579240786993147975744142265710628064751142488213649022559946523229146179037359046054675077003827958548495288027832489069937225848553312256822231922379234306673635523254009026075495433662022047800847619070228572845532123704790547497097429282708019682942774461292641343782542952735368402034575858602722172036274617131789162848625608921307133574510568922367476441500221748648883677575805607275972100927006524305347372659875225535262037157415889472859439433318640015530952528962628702552955566615549542266843755094733118085845451635895053181042709023861698327762364187073787023157550559657160010652171858564842008549159809774981974046183328664123100343073734013876858842185327081905617689496747919900663016308119487324621372598613885861886554427927864947695123497072370854998331757621315187905386536332903396481832959235859210613917728 (5*x) % 32
def ds (x : Nat) := if 531441 ≤ x then slow x else low (x/729) + low (x%729)

set_option maxRecDepth 2000 in
theorem low_spec : allN (fun x => low x == slow x) 729 = true := by decide +kernel

theorem low_eq (x : Nat) (hx : x < 729) : low x = s x := by
  exact (eq_of_beq (allN_spec low_spec x hx)).trans (slow_eq x)

theorem ds_eq (x : Nat) : ds x = s x := by
  unfold ds
  split
  · exact slow_eq x
  · rw [low_eq _ (by omega),low_eq _ (by omega)]
    have h := s_prefix (x/729) 3 (x%729) (by change x%729 < 729; omega)
    rw [show 9^3 = 729 by decide, show x/729*729+x%729=x by omega] at h
    exact h.symm
/-- State x encodes the signed coordinate x−3199. -/
def tick (i x : Nat) :=
  (if 3199 ≤ x then x + ds (x-3199) else x + 6399 - ds (3198-x)) - ds i

def decode (x : Nat) : Int := (x : Int) - 3199

theorem tick_eq (i x : Nat) (hi : i < 6561) :
    decode (tick i x) = update 6399 0 i (decode x) := by
  have b := s_le_of_lt_pow 4 i hi
  have c := s_le_self (3198-x)
  unfold decode tick update
  simp only [ds_eq, Nat.add_zero]
  by_cases h : 3199 ≤ x
  · rw [if_pos h,if_pos (by omega), show ((x:Int)-3199).toNat = x-3199 by omega]
    omega
  · rw [if_neg h,if_neg (by omega), show (-1-((x:Int)-3199)).toNat = 3198-x by omega]
    omega

def walk (a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => walk a n (tick (a+n) x)

theorem walk_eq (a n x : Nat) (h : a+n ≤ 6561) :
    decode (walk a n x) = run 6399 0 a n (decode x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih _ (by omega), tick_eq _ _ (by omega), run]

def good (t x : Nat) := run 6399 0 0 t (decode x) = run 6399 0 0 682 6544

theorem chain (a n x : Nat) (h : a+n ≤ 6561) (g : good a (walk a n x)) :
    good (a+n) x := by
  unfold good at *
  rw [splitRun, Nat.zero_add, ← walk_eq a n x h]
  exact g

/-- 0 denotes all states and 1 the target. Any other numeral is a bit set. -/
def has (mask x : Nat) : Bool :=
  if mask = 0 then true else if mask = 1 then x == 9743 else (mask >>> x) % 2 == 1

def cert (t mask : Nat) := ∀ x < 10198, has mask x = true → good t x

def test (a n src dst x : Nat) : Bool :=
  decide (10198 ≤ x) || !has src x || (decide (walk a n x < 10198) && has dst (walk a n x))

def check (a n src dst : Nat) :=
  allN (fun i => allN (fun j => test a n src dst (i*81+j)) 81) 126

theorem check_sound {a n src dst : Nat} (h : check a n src dst = true)
    (bound : a+n ≤ 6561) (hc : cert a dst) : cert (a+n) src := by
  intro x hx hx'
  have t := allN_spec (allN_spec h (x/81) (by omega)) (x%81) (by omega)
  simp only [show x/81*81 + x%81 = x by omega,test,hx',show decide (10198 ≤ x) = false by simp [Nat.not_le.mpr hx],Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  exact chain _ _ _ bound (hc _ t.1 t.2)

theorem finish : cert 682 1 := by
  intro x _ h
  simp [has] at h
  subst x
  rfl

end Nonary.Base

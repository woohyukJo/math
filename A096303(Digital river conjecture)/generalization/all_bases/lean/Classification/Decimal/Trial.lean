import Classification.Decimal.Path

namespace Classification.Decimal.Ascend

def threshold (i : Nat) := if i≤11 then 5 else 18

def canReturn (K c t r : Nat) : Bool :=
  decide (18≤K) && decide (t+1≤23) && decide (r<100) &&
  decide (r+sum r+sum t+2+threshold (t+1)≤K+c)

/-- Stop at the first exit or at clock 100. -/
def inspect (c K : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100≤x)
  | n+1,i,x =>
    if 100≤x then true
    else if sum i≤x+sum x+c then inspect c K n (i+1) (x+sum x+c-sum i)
    else canReturn K c (i+1) (sum i-(x+sum x+c)-1)

def weight (c i x : Nat) :=
  if threshold i≤x ∨ i≤1 ∨ (i=2 ∧ 3≤c) then 0
  else if i≤3 then 18 else if i≤4 then 27 else 36

def table (c : Nat) : Bool :=
  (List.range 24).all fun i => (List.range 27).all fun x =>
    !(allowed c i x && decide (i≤11 ∨ threshold i≤x)) ||
      inspect c (weight c i x) (100-i) i x

set_option maxHeartbeats 6000000 in
theorem tables : table 2=true ∧ table 3=true ∧ table 4=true ∧ table 5=true := by
  decide +kernel

variable {c K i x y : Nat}

/-- A verified local path ending either above the next boundary or
    with a short downward exit and an explicit budget for recovery. -/
inductive Trial (c K : Nat) : Nat → Nat → Prop
  | top {i x} (time : i≤100) (high : 100≤x) : Trial c K i x
  | step {i x y} (time : i<100) (size : x<100) (eq : y+D.s i=x+D.s x+c)
      (later : Trial c K (i+1) y) : Trial c K i x
  | dip {i x r} (size : x<100) (eq : x+D.s x+c+1+r=D.s i)
      (positive : 18≤K) (time : i+2≤23) (low : r<100)
      (budget : r+D.s r+D.s (i+1)+2+threshold (i+2)≤K+c) : Trial c K i x

theorem sound {n : Nat} (time : i+n=100) (check : inspect c K n i x=true) :
    Trial c K i x := by
  induction n generalizing i x with
  | zero =>
    rw [inspect] at check
    exact .top (by omega) (of_decide_eq_true check)
  | succ n ih =>
    rw [inspect] at check
    split at check
    next big => exact .top (by omega) big
    next small =>
      have t : i<100 := by omega
      have u : x<100 := by omega
      split at check
      next le =>
        refine .step t u ?_ (ih (by omega) check)
        rw [digit t,digit u];omega
      next neg =>
        let r := sum i-(x+sum x+c)-1
        change canReturn K c (i+1) r=true at check
        simp only [canReturn,Bool.and_eq_true,decide_eq_true_eq] at check
        obtain ⟨⟨⟨hk,hi⟩,hr⟩,budget⟩ := check
        refine .dip u ?_ hk hi hr ?_
        · rw [digit t,digit u];unfold r;omega
        rw [digit hr,digit (show i+1<100 by omega)]
        exact budget

theorem checked (hc : 2≤c ∧ c≤5) (hi : i≤23) (hx : x<27)
    (ph : allowed c i x=true) (ok : i≤11 ∨ threshold i≤x) :
    Trial c (weight c i x) i x := by
  have g : table c=true := by
    rcases (show c=2 ∨ c=3 ∨ c=4 ∨ c=5 by omega) with rfl|rfl|rfl|rfl
    · exact tables.1
    · exact tables.2.1
    · exact tables.2.2.1
    exact tables.2.2.2
  simp only [table,List.all_eq_true,List.mem_range] at g
  have test := g i (by omega) x hx
  rw [ph,decide_eq_true ok] at test
  apply sound (n:=100-i) (by omega)
  exact test

/-- In a 100-word, a successful path with no downward exit is a lower
    comparison for every higher input in the same residue. -/
theorem raise (path : Trial c 0 i x) (le : x≤y) (eq : x%9=y%9) :
    Trial c 0 i y := by
  induction path generalizing y with
  | top ht hx => exact .top ht (by omega)
  | @step i x z ht hx e _ ih =>
    by_cases big : 100≤y
    · exact .top (by omega) big
    have phase : D.EqD x y := by
      refine ⟨((x/9:Nat):Int)-((y/9:Nat):Int),?_⟩
      change (x:Int)=y+9*_
      omega
    have f : x+D.s x≤y+D.s y := D.monotone phase le (by change y<1000;omega)
    let w := y+D.s y+c-D.s i
    apply Trial.step (y:=w) ht (by omega) (by unfold w;omega)
    have := residue x
    have := residue y
    apply ih (by unfold w;omega)
    unfold w;omega
  | dip _ _ hk _ _ _ => omega

theorem direct (hc : 2≤c ∧ c≤5) (hi : i≤23)
    (ph : allowed c i x=true) (le : threshold i≤x) :
    Trial c 0 i x := by
  let y := threshold i+(x-threshold i)%9
  have ty : threshold i≤y := by unfold y;omega
  have small : y<27 := by unfold y threshold;split <;> omega
  have same : y%9=x%9 := by unfold y;omega
  have phase : allowed c i y=true := by
    simp only [allowed,decide_eq_true_eq] at ph ⊢
    omega
  have path := checked hc hi small phase (.inr ty)
  rw [weight,if_pos (.inl ty)] at path
  exact raise path (by unfold y;omega) same

theorem entry (hc : 2≤c ∧ c≤5) (hi : i≤11) (ph : allowed c i x=true) :
    Trial c (weight c i x) i x := by
  by_cases big : threshold i≤x
  · rw [weight,if_pos (.inl big)]
    exact direct hc (by omega) ph big
  apply checked hc (by omega) _ ph (.inl hi)
  unfold threshold at big;split at big <;> omega

end Classification.Decimal.Ascend

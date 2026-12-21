import Classification.OctalBounds
import Classification.OctalAscendCheck

namespace Classification.Octal.Ascend

variable {a c K i x y : Nat}

/-- A verified local path ending either above the next boundary or
    with a short downward exit and an explicit budget for recovery. -/
inductive Trial (c K : Nat) : Nat → Nat → Prop
  | top {i x} (time : i≤64) (high : 64≤x) : Trial c K i x
  | step {i x y} (time : i<64) (size : x<64) (eq : y+O.s i=x+O.s x+c)
      (later : Trial c K (i+1) y) : Trial c K i x
  | dip {i x r} (size : x<64) (eq : x+O.s x+c+1+r=O.s i)
      (positive : 14≤K) (time : i+2≤17) (low : r<64)
      (budget : r+O.s r+O.s (i+1)+2+threshold (i+2)≤K+c) : Trial c K i x

theorem digit {x : Nat} (hx : x<64) : O.s x=sum x := by
  have e : O.s x=O.s (x/8)+x%8 := O.s_div _
  rw [e,O.small (x/8) (by change _<8;omega),sum,Nat.add_comm]

theorem sound {n : Nat} (time : i+n=64) (check : inspect c K n i x=true) :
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
      have t : i<64 := by omega
      have u : x<64 := by omega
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
        rw [digit hr,digit (show i+1<64 by omega)]
        exact budget

structure Case (a c : Nat) : Prop where
  base : a=1 ∨ a=2
  coeff : c=a ∨ c=a+1

theorem checked (h : Case a c) (hi : i≤17) (hx : x<19)
    (ph : allowed a c i x=true) (ok : i≤9 ∨ threshold i≤x) :
    Trial c (weight a c i x) i x := by
  have g : table a c=true := by
    obtain ⟨b,j⟩ := h
    rcases j with rfl|rfl <;> rcases b with rfl|rfl
    · exact tables.1
    · exact tables.2.2.1
    · exact tables.2.1
    exact tables.2.2.2
  simp only [table,List.all_eq_true,List.mem_range] at g
  have test := g i (by omega) x hx
  rw [ph,decide_eq_true ok] at test
  apply sound (n:=64-i) (by omega)
  exact test

/-- In a 64-word, a successful path with no downward exit is a lower
    comparison for every higher input in the same residue. -/
theorem raise (path : Trial c 0 i x) (le : x≤y) (eq : x%7=y%7) :
    Trial c 0 i y := by
  induction path generalizing y with
  | top ht hx => exact .top ht (by omega)
  | @step i x z ht hx e _ ih =>
    by_cases big : 64≤y
    · exact .top (by omega) big
    have phase : O.EqD x y := by
      refine ⟨((x/7:Nat):Int)-((y/7:Nat):Int),?_⟩
      change (x:Int)=y+7*_
      omega
    have f : x+O.s x≤y+O.s y := O.monotone phase le (by change y<512;omega)
    let w := y+O.s y+c-O.s i
    apply Trial.step (y:=w) ht (by omega) (by unfold w;omega)
    have := residue x
    have := residue y
    apply ih (by unfold w;omega)
    unfold w;omega
  | dip _ _ hk _ _ _ => omega

theorem direct (h : Case a c) (hi : i≤17)
    (ph : allowed a c i x=true) (le : threshold i≤x) :
    Trial c 0 i x := by
  let y := threshold i+(x-threshold i)%7
  have ty : threshold i≤y := by unfold y;omega
  have small : y<19 := by unfold y threshold;split <;> omega
  have same : y%7=x%7 := by unfold y;omega
  have phase : allowed a c i y=true := by
    have e : (i+1+6*(y+c))%7=(i+1+6*(x+c))%7 := by omega
    unfold allowed at *
    rw [e];exact ph
  have path := checked h hi small phase (.inr ty)
  rw [weight,if_pos (.inl ty)] at path
  exact raise path (by unfold y;omega) same

theorem entry (h : Case a c) (hi : i≤9) (ph : allowed a c i x=true) :
    Trial c (weight a c i x) i x := by
  by_cases big : threshold i≤x
  · rw [weight,if_pos (.inl big)]
    exact direct h (by omega) ph big
  apply checked h (by omega) _ ph (.inl hi)
  unfold threshold at big;split at big <;> omega

end Classification.Octal.Ascend

import Classification.Decimal.PairCycle.Defs

namespace Classification.Decimal.PairCycle

open Ascend (cap capBound)
set_option Elab.async false

/-- Check a reverse word with a nonnegative extra coefficient L. -/
private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | i+1,y => decide (y≤V) && test H V L i (max H (cap y+L-dig i))

variable {H V L N y : Nat}

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
private theorem revSound (small : V<2000) (floor : H≤y) (len : N≤10000)
    (check : test H V L N y=true) :
    ∃ f : Nat → Nat, f N=y ∧ (∀ i≤N, H≤f i ∧ f i≤V) ∧
      ∀ i<N, ∀ x≤f (i+1), x+D.s x+L≤f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i≤j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i=j
    · subst i
      rw [show F (j+1)=y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

private theorem cyclic (small : V<2000) (floor : H≤V)
    (check : test H V L 10000 V=true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000<10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤f (i%10000+1) := by
    by_cases last : i%10000+1=10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1=(i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i=D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c≤(f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem zeroWord : D.Rev 0 1000 1839 false :=
  cyclic (L:=0) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem oneWord : D.Rev 1 108 1177 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

/-- With four starting digits a separation of nine digits leaves
    three more for bounding the loss. This reaches length twelve. -/
private theorem raised : D.Rev 1 1000 (10^12) false := by
  apply D.boost (C:=1) (u:=4) (j:=9) (v:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact D.revMono zeroWord (by decide) (by decide) (by decide)

/-- At the first power above 9m, the excess only needs to handle
    a floor equal to nine times the digit length p. For large p
    reuse the bound at p, then raise its coefficient once. -/
private theorem unbounded (m : Nat) (hm : 112≤m) :
    D.Rev 0 (9*m) (12*(9*m)) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨q,lo,hi⟩ := D.ilog (9*m) (by omega)
    change 10^q≤9*m at lo
    change 9*m<10^(q+1) at hi
    let p := q+1
    have top : 10^p≤10*(9*m) := by unfold p;rw [Nat.pow_succ];omega
    have extra : D.Rev 1 (9*p) (2*(9*m)) false := by
      by_cases short : p≤12
      · exact D.revMono oneWord (by omega) (by omega) (by omega)
      by_cases mid : p≤111
      · have : 10^12≤10^q := D.pow_mono (by unfold p at short;omega : 12≤q)
        exact D.revMono raised (by omega) (by omega) (by omega)
      have growth : 300*q+600<10^q := Reverse.growth D _ (by unfold p at mid;omega)
      have prev := ih p (by unfold p;omega) (by omega)
      let t := q/4
      have ht : 4≤t ∧ 4*t≤q ∧ q<4*(t+1) ∧ 5≤t-1 := by
        unfold p at mid;unfold t;omega
      have size : 12*(9*p)≤10^t := by
        have g : 300*(t-1)+600<10^(t-1) := Reverse.growth D _ ht.2.2.2
        have eq : 10^t=10*10^(t-1) := by rw [← Nat.pow_succ',show (t-1).succ=t by omega]
        unfold p;omega
      have base : D.Rev 0 (9*p) (10^t) false :=
        D.revMono prev (by omega) (Nat.le_refl _) size
      have rise : D.Rev 1 (9*p) (10^(4*t)) false :=
        D.boostFour (u:=t) (c:=1) ht.1 (by decide) base
      have : 10^(4*t)≤10^q := D.pow_mono ht.2.1
      exact D.revMono rise (by omega) (Nat.le_refl _) (by omega)
    have start : 9*m≤10^p+9*p := by unfold p;omega
    have pivot : D.Rev 0 (9*m) (10^p+2*(9*m)) false :=
      D.powPivot (C:=0) (L:=9*p) p start (by change ((9*p:Nat):Int)+0≤(9*p:Nat);omega) extra
    exact D.revMono pivot (by omega) (Nat.le_refl _) (by omega)

theorem large {m : Nat} (hm : 14≤m) : D.Rev 0 (9*m) (Cap m) false ∧ Cap m<10^m := by
  have size : 300*m+600<10^m := Reverse.growth D m (by omega)
  rw [Cap,if_neg (by omega : m≠2),if_neg (by omega : m≠3),if_neg (by omega : ¬m≤13)]
  split
  · exact ⟨D.revMono zeroWord (by omega) (by omega) (Nat.le_refl _),by omega⟩
  exact ⟨unbounded m (by omega),by omega⟩

end Classification.Decimal.PairCycle

import Classification.Decimal.PairCycle.Defs

namespace Classification.Decimal.PairCycle
open Ascend

set_option Elab.async false

/-- Each recursive call advances one step, or two if a dip occurs.
    At m=0 dips are forbidden. At m=14 each dip must clear the target
    in its next step, so the same test works for all larger m. -/
private def trial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100≤x)
  | n+1,i,x =>
    if 100≤x then true
    else decide (i<100) &&
      (if sum i≤x+sum x+c then trial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2≤m) && decide (i+2≤100) && decide (r<100) &&
         decide (cost≤9*m+c) &&
         (if m=14 then decide (100+cost≤9*m+c)
          else trial c m n (i+2) (9*m+c-cost)))

private def first (c p i : Nat) :=
  (i+1+9+(if i%2=0 then p else 9-p)-c)%9

private instance {c p i x : Nat} : Decidable (PairCycle.Ready c p i x) := by
  unfold PairCycle.Ready
  infer_instance

/-- Exactly one residue modulo nine must be tested at each clock.
    Twelve consecutive candidates cover its representatives below 100. -/
private def rows (c p m : Nat) :=
  (List.range (if m=0 then 100 else Limit m+1)).all fun i =>
    (List.range 12).all fun k =>
      let x := first c p i+9*k
      (m==0 && !decide (PairCycle.Ready c p i x)) || trial c m 100 i x

private def tests (c p : Nat) :=
  rows c p 0 && (List.range' 2 13).all (fun m => rows c p m)

section
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

private theorem test06 : tests 0 6=true := by decide +kernel
private theorem test13 : tests 1 3=true := by decide +kernel
private theorem test16 : tests 1 6=true := by decide +kernel

end

variable {c p C i x m n : Nat}

private theorem tested (mode : Mode c p) (ord : m=0 ∨ (2≤m ∧ m≤14))
    (tag : Tag c p i x) (time : i<(if m=0 then 100 else Limit m+1))
    (small : x<100) (ok : m=0 → PairCycle.Ready c p i x) :
    trial c m 100 i x=true := by
  have suite : tests c p=true := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact test06
    · exact test13
    exact test16
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c p m=true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  have shift : first c p i+9*(x/9)=x := by
    unfold first
    unfold Tag at tag
    unfold Mode at mode
    split at tag <;> split <;> omega
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time (x/9) (by omega)
  rw [shift,Bool.or_eq_true] at g
  apply g.resolve_left
  intro bad
  rw [Bool.and_eq_true,beq_iff_eq] at bad
  have e := bad.2
  rw [decide_eq_true (ok bad.1)] at e
  contradiction

private theorem sound (align : 100 ∣ C)
    (bd : 2≤m → ∃ M, PairCycle.Boundary C M ∧ (M=m ∨ m=14 ∧ 14≤M))
    (time : i≤100) (g : trial c m n i x=true) : Reaches100 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [trial,decide_eq_true_eq] at g
    exact finish time g
  | succ n ih =>
    by_cases top : 100≤x
    · exact finish time top
    rw [trial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<100 := by omega
    have clock := Speed.prefixDigits (n:=2) align ht
    have value := Speed.prefixDigits (n:=2) align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2≤m) && decide (i+2≤100) && decide (r<100) &&
        decide (cost≤9*m+c) && (if m=14 then decide (100+cost≤9*m+c)
          else trial c m n (i+2) (9*m+c-cost)))=true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,⟨_,_,pos,drop⟩,matchM⟩ := bd hm
      have a := Ascend.boundary align pos drop
      have room := a.room (by omega)
      have below := a.below (by omega) r hr
      rw [digit hr] at below
      have clk := a.above (i+1) (by omega)
      rw [digit (by omega : i+1<100)] at clk
      have tail : Reaches100 c C (i+2) (9*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact finish t (by omega)
        next small =>
          rw [show M=m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:=C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

theorem start100 {C c p i x : Nat} (mode : Mode c p) (align : 100 ∣ C)
    (tag : Tag c p i x) (lim : i<100) (good : PairCycle.Ready c p i x) :
    Reaches100 c C i x := by
  by_cases top : 100≤x
  · exact finish (by omega) top
  exact sound align (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lim (by omega) (fun _ => good))

theorem return100 {C c p i x m : Nat} (mode : Mode c p) (bd : PairCycle.Boundary C m)
    (tag : Tag c p i x) (lim : i≤Limit m) : Reaches100 c C i x := by
  have hm := bd.1
  have align : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) bd.2.1
  have hi : i≤100 := by unfold Limit at lim;split at lim <;> omega
  by_cases top : 100≤x
  · exact finish hi top
  have time : i<(if min m 14=0 then 100 else Limit (min m 14)+1) := by
    rw [if_neg (by omega : min m 14≠0)]
    unfold Limit at *
    split at lim <;> split <;> omega
  have g := tested mode (m:=min m 14) (by omega) tag time (by omega) (by intro;omega)
  exact sound align (fun _ => ⟨m,bd,by omega⟩) hi g

end Classification.Decimal.PairCycle

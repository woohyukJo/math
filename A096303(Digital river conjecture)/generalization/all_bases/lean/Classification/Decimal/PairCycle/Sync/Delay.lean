import Classification.Decimal.PairCycle.Sync.Seed

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track phase boundStep boundStepSpec)

set_option Elab.async false

/-- In the first word the clock prefix costs only one unit.
    Allow a fresh entry at any clock from 120 onward. -/
private def firstScan : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v≤22)
  | n+1,i,v => decide (v≤1122) && firstScan n (i+1)
      (boundStep 1 54 i (if i%2=0 then 6 else 3) v)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem firstChecked : firstScan 9880 120 54=true := by decide +kernel

attribute [local irreducible] firstScan

variable {m i j x y : Nat}

private theorem startScan (lo : 120≤i) (hi : i≤10000) :
    ∃ v, firstScan (10000-i) i v=true := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i+1=120
    · rw [e];exact ⟨54,firstChecked⟩
    obtain ⟨v,g⟩ := ih (by omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,firstScan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

private theorem firstWord (lo : 120≤i) (hi : j≤10000) (low : x≤54)
    (tag : Stamp 3 2 1 i x) (p : Track 2 1 i x j y) :
    y≤1122 ∧ (j=10000 → y≤54) := by
  suffices run : ∃ v, firstScan (10000-j) j v=true ∧ y≤max 54 v by
    obtain ⟨v,test,h⟩ := run
    by_cases last : j=10000
    · rw [show 10000-j=0 by omega,firstScan,decide_eq_true_eq] at test
      omega
    rw [show 10000-j=10000-(j+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    omega
  induction p with
  | start =>
    obtain ⟨v,test⟩ := startScan lo hi
    exact ⟨v,test,by omega⟩
  | @step t v z past le _ ih =>
    obtain ⟨b,test,small⟩ := ih (by omega)
    rw [show 10000-t=10000-(t+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    have lab : phase 1 0 t v=(if t%2=0 then 6 else 3) := by
      have old := (tag.last past).2
      unfold phase at old ⊢
      split at old <;> split <;> omega
    have top := boundStepSpec (by omega : max 54 b<20000) small hi lab
      (by omega : z+D.s t≤v+D.s v+1)
    exact ⟨_,test.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

private theorem firstPart (hm : 6≤m) (time : 10^m+120≤i)
    (stop : j≤10^m+10000) (low : x≤54)
    (tag : Stamp 3 2 0 i x) (path : Track 2 0 i x j y) :
    y≤1122 ∧ (j=10^m+10000 → y≤54) := by
  have size : 10000≤10^m := D.pow_mono (by omega : 4≤m)
  have := path.time
  have a : 1*10^m+(i-10^m)=i := by omega
  have b : 1*10^m+(j-10^m)=j := by omega
  have g := Stamp.removeClock (Q:=1) (n:=m) (i:=i-10^m)
    (by rw [a];exact tag : Stamp 3 2 0 _ x) (by omega)
  have t := Envelope.removeClock (Q:=1) (n:=m) (i:=i-10^m) (j:=j-10^m)
    (by rw [a,b];exact path : Track 2 0 _ x _ y) (by omega)
  rw [D.small 1 (by decide)] at g t
  have h := firstWord (by omega) (by omega) low g t
  exact ⟨h.1,fun _ => h.2 (by omega)⟩

private theorem laterWords (hm : 6≤m) :
    Block 3 2 0 (10^m+10000) (10^(m+1)-(10^m+10000)) 0 240 1330 240 := by
  let q := 10^(m-4)+1
  have start : 10^m+10000=q*10^4 := by
    unfold q;rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega : 4≤m)]
  have span : 10^(m+1-4)=10*10^(m-4) := by
    rw [← Nat.pow_succ',show (m-4).succ=m+1-4 by omega]
  have pos : 0<10^(m-4) := D.pow_pos _
  have later : q<10^(m+1-4) := by rw [span];unfold q;omega
  rw [start]
  apply suffix (by decide : 1≤4) (by omega : 4≤m+1) later (by intro;omega) _
    (fun _ h => weak h)
  intro t lo hi
  rw [span] at hi
  have top : t/10^(m-4)<10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have first : 1≤t/10^(m-4) := (Nat.le_div_iff_mul_le pos).mpr (by unfold q at lo;omega)
  have e : D.s t=D.s (t/10^(m-4))+D.s (t%10^(m-4)) := D.splitDigit t (m-4)
  rw [D.small _ top] at e
  have paid : 2≤D.s t := by
    by_cases eq : t/10^(m-4)=1
    · have rem := Nat.div_add_mod t (10^(m-4))
      rw [eq,Nat.mul_one] at rem
      have := D.s_pos (t%10^(m-4)) (by unfold q at lo;omega)
      omega
    omega
  exact ⟨D.s t-2,by rw [D.s_zero];omega,.inl rfl⟩

theorem delay {m i j x y : Nat} (hm : 6≤m) (time : 10^m+120≤i)
    (endAt : j≤10^(m+1)) (low : x≤54) (tag : Stamp 3 2 0 i x)
    (path : Track 2 0 i x j y) : y≤1330 := by
  by_cases early : j≤10^m+10000
  · have := (firstPart hm time early low tag path).1;omega
  have later := laterWords hm
  by_cases late : 10^m+10000≤i
  · exact (later late (by omega) (by omega) tag path).1
  obtain ⟨v,left,right⟩ := path.cutAt (by omega : i≤10^m+10000) (by omega)
  have := (firstPart hm time (Nat.le_refl _) low tag left).2 rfl
  exact (later (Nat.le_refl _) (by omega) (by omega) (tag.last left) right).1

end Classification.Decimal.PairCycle.Sync

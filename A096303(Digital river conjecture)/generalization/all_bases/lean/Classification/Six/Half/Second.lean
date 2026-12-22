import Classification.Six.Half.Trim
import Classification.Six.Half.Third
import Classification.Six.Windows

namespace Classification.Six.Half
open Clock Fast

variable {h t v : Nat}

theorem deadline (hh : 4≤h) :
    Hit 3 0 9 (15*6^(h-2)+2) (6^h) := by
  obtain ⟨w,r⟩ := nine
  obtain ⟨a,b⟩ := pair (by omega : 2≤h-2)
  have p := early (by omega : 2≤h-2) a b (pathMark r rfl)
  have size : 36*6^(h-2)=6^h := by
    change 6^2*_=_
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2≤h)]
  rw [size] at p
  exact p.pre r

/-- The first output at or above P in the comparison starting at 9.
    The index t is the input clock responsible for the crossing. -/
theorem crossing (hh : 88≤h) :
    ∃ t v, 6^(h-1)+6^(h-7)<t ∧ t≤15*6^(h-2)+1 ∧ v≤5*h+3 ∧
      One.Mark 3 (t+1) (6^h+v) ∧ Below 3 (6^h) 0 9 (t+1) (6^h+v) := by
  obtain ⟨j,y,lim,hit,p⟩ := deadline (by omega : 4≤h)
  have sz : 36≤6^h := R.pow_mono (by omega : 2≤h)
  have small : 36≤6^(h-18) := R.pow_mono (by omega : 2≤h-18)
  obtain ⟨t,v,time,low,q,b⟩ := trim p (by omega : 9<6^h) hit
  have phase : One.Mark 3 0 9 := rfl
  refine ⟨t,v,?_,by omega,low,pathMark q phase,b⟩
  by_cases late : 6^(h-1)+6^(h-7)<t
  · exact late
  have r := (windows hh (by omega : 9≤6^(h-18))).2.1
    (by omega : t+1≤6^(h-1)+6^(h-7)+1) phase q
  omega

theorem resetMark (hh : 96≤h) (g : One.Mark 3 (t+1) (6^h+v)) :
    phase 4 0 (6^(h-1)+t) v=2*One.code (36-(6^(h-1)+t)%36)%5 ∧
    Tagged 2 4 0 (6^(h-1)+t) v := by
  have d : 36 ∣ 6^(h-1) := Nat.pow_dvd_pow 6 (by omega : 2≤h-1)
  have a := power h
  have b := power (h-1)
  have eq : phase 4 0 (6^(h-1)+t) v=phase 3 0 (t+1) (6^h+v) := by
    unfold phase;omega
  have tag := (tagged g).2
  refine ⟨?_,.inr rfl,?_⟩
  · rw [eq,g,show (6^(h-1)+t)%36=t%36 by omega]
    exact One.rotate t
  rw [eq,show side 2 (6^(h-1)+t)=side 1 (t+1) by unfold side;split <;> split <;> omega]
  exact tag

/-- Actual second reset on the branch starting at height nine. -/
theorem second (hh : 96≤h) :
    ∃ I v, 2*6^(h-1)+6^(h-7)<I ∧ 2*I≤7*6^(h-1)+2 ∧ v≤5*h+3 ∧
      phase 4 0 I v=2*One.code (36-I%36)%5 ∧ Tagged 2 4 0 I v ∧
      R.Reaches (Sort.inner h) (pos R h (6^(h-1)) 9) (pos R h I v) := by
  obtain ⟨t,v,lo,hi,small,m,b⟩ := crossing (by omega : 88≤h)
  have eq : 6^(h-1)=6*6^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have sz : 36≤6^(h-2) := R.pow_mono (by omega : 2≤h-2)
  obtain ⟨phaseEq,tag⟩ := resetMark hh m
  refine ⟨6^(h-1)+t,v,by omega,by omega,small,phaseEq,tag,?_⟩
  have pay : ∀ u<t+1, R.s (6^(h-1)+u)+3=R.s u+4 := by
    intro u lt
    have q := splitPrefix (h-1) (by decide : clean 1 5=true) (by omega : u<5*6^(h-1))
    rw [Nat.one_mul,show R.s (6^(h-1))=1 from R.powSum _] at q
    omega
  have r := liftBelow hh (pushClock b pay)
  rw [Nat.add_zero,← Nat.add_assoc,readReset (by omega : 0<6^(h-1)+t+1),Nat.add_sub_cancel] at r
  exact r

end Classification.Six.Half

import Classification.Decimal.Early.SixLocal
import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Early
open Ascend

def Recover := ∀ {m c C B i x : Nat},
  2≤m → 10^m ∣ C → 10^m ∣ B → 0<B →
  D.s (C-1)+12≤D.s (B-1)+c → D.s C+9*m+10≤D.s (B-1)+c →
  i<C → C≤i+10^m → B≤x → D.s (C-1)≤D.s x+c+9*m →
  ∃ j y, i<j ∧ j≤C+2 ∧ B≤y ∧ Path c i x j y

variable {i x C T : Nat}

/-- Replace an attained target by the boundary selected by the highest
    differing digit of the clock and the position divided by ten. -/
private theorem waitSix (recov : Recover) (align : 100 ∣ C)
    (early : i<C) (top : 10*C≤x) :
    ∃ B j y, 100 ∣ B ∧ 10*B≤x ∧ i<j ∧ j≤B+2 ∧ 10*B≤y ∧ Path 6 i x j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,digit⟩ :=
    chooseBoundary align early (by omega : C≤x/10)
  have bd : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) div
  have b : D.s (10*B-1)=D.s (B-1)+9 := by
    rw [show 10*B-1=10*(B-1)+9 by omega]
    exact D.digit _ _ (by decide)
  have d : D.s x=D.s (x/10)+x%10 := D.s_div _
  obtain ⟨j,y,prog,lim,hit,p⟩ :=
    recov (c:=6) (i:=i) (x:=x) hm div (Nat.dvd_mul_left_of_dvd div 10)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,j,y,bd,by omega,prog,lim,hit,p⟩

/-- When a target is reached at its clock or within the next two
    steps, use the local 100-row comparison unless the next target
    has already been reached. Every branch advances the clock. -/
private theorem stepSix (recov : Recover) (align : 100 ∣ C) (time : i≤C+2)
    (top : 10*C≤x) (ph : allowed 6 i x=true) :
    ∃ B j y, 100 ∣ B ∧ (10*B≤x ∨ B=C+100) ∧
      i<j ∧ j≤B+2 ∧ 10*B≤y ∧ Path 6 i x j y := by
  have wait {A : Nat} (div : 100 ∣ A) (early : i<A) (high : 10*A≤x) :
      ∃ B j y, 100 ∣ B ∧ (10*B≤x ∨ B=C+100) ∧
        i<j ∧ j≤B+2 ∧ 10*B≤y ∧ Path 6 i x j y := by
    obtain ⟨B,j,y,bd,low,g⟩ := waitSix recov div early high
    exact ⟨B,j,y,bd,.inl low,g⟩
  by_cases early : i<C
  · exact wait align early top
  have bd := Nat.dvd_add align (Nat.dvd_refl 100)
  by_cases high : 10*(C+100)≤x
  · exact wait bd (by omega) high
  have start : C+(i-C)=i := by omega
  have height : 10*C+(x-10*C)=x := Nat.add_sub_of_le top
  obtain ⟨j,y,lim,hit,p⟩ := localSix (x:=x-10*C) align (by omega : i-C≤2)
    (by rw [start,height];exact ph)
  rw [start,height] at p
  exact ⟨C+100,j,y,bd,.inr rfl,p.strict (by omega),by omega,by omega,p⟩

private theorem reachSix {C i x : Nat} (recov : Recover) (tot : 100 ∣ T)
    (align : 100 ∣ C) (le : C≤T) (time : i≤C+2)
    (top : 10*C≤x) (ph : allowed 6 i x=true) :
    ∃ j y, j≤T+2 ∧ 10*T≤y ∧ Path 6 i x j y := by
  by_cases hit : 10*T≤x
  · exact ⟨i,x,by omega,hit,.refl _ _⟩
  obtain ⟨B,j,y,div,low,prog,lim,high,p⟩ := stepSix recov align time top ph
  have bound : B≤T := by
    obtain ⟨a,e⟩ := align
    obtain ⟨b,f⟩ := tot
    omega
  obtain ⟨k,z,t,h,q⟩ := reachSix recov tot div bound lim high (p.phase ph)
  exact ⟨k,z,t,h,p.trans q⟩
termination_by T+2-i
decreasing_by omega

theorem six {i x T : Nat} (recov : Recover) (align : 100 ∣ T) (pos : 0<T)
    (time : i≤2) (ph : allowed 6 i x=true) :
    ∃ j y, j≤T+2 ∧ 10*T≤y ∧ Path 6 i x j y :=
  reachSix recov align (Nat.dvd_zero _) (Nat.le_of_lt pos) time (Nat.zero_le _) ph

end Classification.Decimal.Early

import Classification.Six.Fast.Local
import Classification.Six.Fast.Recover
import Classification.Six.Fast.Control

namespace Classification.Six.Fast

variable {a c i x C T : Nat}

/-- Replace an attained target by the boundary selected by the highest
    differing digit of the clock and the position divided by six. -/
private theorem waitSix (co : 4≤c ∧ c≤7) (align : 36 ∣ C)
    (early : i<C) (top : 6*C≤x) :
    ∃ B j y, 36 ∣ B ∧ 6*B≤x ∧ i<j ∧ j≤B+2 ∧ 6*B≤y ∧ Path c i x j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,digit⟩ :=
    chooseBoundary align early (by omega : C≤x/6)
  have bd : 36 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 6 hm) div
  have b : R.s (6*B-1)=R.s (B-1)+5 := by
    rw [show 6*B-1=6*(B-1)+5 by omega]
    exact R.digit _ _ (by decide)
  have d : R.s x=R.s (x/6)+x%6 := R.s_div _
  obtain ⟨j,y,prog,lim,hit,p⟩ :=
    recover control (c:=c) (i:=i) (x:=x) hm div (show 6^(m+1) ∣ 6*B by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 6 div)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,j,y,bd,by omega,prog,lim,hit,p⟩

/-- When a target is reached at its clock or within the next two
    steps, use the local 36-row comparison unless the next target
    has already been reached. Every branch advances the clock. -/
private theorem stepSix (co : 4≤c ∧ c≤7) (align : 36 ∣ C) (time : i≤C+2)
    (top : 6*C≤x) (ph : Tagged a c 0 i x) :
    ∃ B j y, 36 ∣ B ∧ (6*B≤x ∨ B=C+36) ∧
      i<j ∧ j≤B+2 ∧ 6*B≤y ∧ Path c i x j y := by
  have wait {A : Nat} (div : 36 ∣ A) (early : i<A) (high : 6*A≤x) :
      ∃ B j y, 36 ∣ B ∧ (6*B≤x ∨ B=C+36) ∧
        i<j ∧ j≤B+2 ∧ 6*B≤y ∧ Path c i x j y := by
    obtain ⟨B,j,y,bd,low,g⟩ := waitSix co div early high
    exact ⟨B,j,y,bd,.inl low,g⟩
  by_cases early : i<C
  · exact wait align early top
  have bd := Nat.dvd_add align (Nat.dvd_refl 36)
  by_cases high : 6*(C+36)≤x
  · exact wait bd (by omega) high
  have start : C+(i-C)=i := by omega
  have height : 6*C+(x-6*C)=x := Nat.add_sub_of_le top
  obtain ⟨j,y,lim,hit,p⟩ := localBlock (a:=a) (c:=c) co (x:=x-6*C) align (by omega : i-C≤2)
    (by rw [start,height];exact ph)
  rw [start,height] at p
  exact ⟨C+36,j,y,bd,.inr rfl,p.strict (by omega),by omega,by omega,p⟩

theorem reachSix {C i x : Nat} (co : 4≤c ∧ c≤7) (tot : 36 ∣ T)
    (align : 36 ∣ C) (le : C≤T) (time : i≤C+2)
    (top : 6*C≤x) (ph : Tagged a c 0 i x) :
    ∃ j y, j≤T+2 ∧ 6*T≤y ∧ Path c i x j y := by
  by_cases hit : 6*T≤x
  · exact ⟨i,x,by omega,hit,.refl _ _⟩
  obtain ⟨B,j,y,div,low,prog,lim,high,p⟩ := stepSix co align time top ph
  have bound : B≤T := by
    obtain ⟨a,e⟩ := align
    obtain ⟨b,f⟩ := tot
    omega
  obtain ⟨k,z,t,h,q⟩ := reachSix co tot div bound lim high (p.tag ph)
  exact ⟨k,z,t,h,p.trans q⟩
termination_by T+2-i
decreasing_by omega

theorem six {i x T : Nat} (co : 4≤c ∧ c≤7) (align : 36 ∣ T) (pos : 0<T)
    (time : i≤2) (ph : Tagged a c 0 i x) :
    ∃ j y, j≤T+2 ∧ 6*T≤y ∧ Path c i x j y :=
  reachSix co align (Nat.dvd_zero _) (Nat.le_of_lt pos) time (Nat.zero_le _) ph

end Classification.Six.Fast

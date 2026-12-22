import Classification.Seven.Fast.Local
import Classification.Seven.Fast.Recover
import Classification.Seven.Fast.Control

namespace Classification.Seven.Fast

variable {c i x C T : Nat}

/-- Replace an attained target by the boundary selected by the highest
    differing digit of the clock and the position divided by seven. -/
private theorem waitSeven (co : c=4 ∨ c=7 ∨ c=8) (align : 49 ∣ C)
    (early : i<C) (top : 7*C≤x) :
    ∃ B j y, 49 ∣ B ∧ 7*B≤x ∧ i<j ∧ j≤B+2 ∧ 7*B≤y ∧ Path c i x j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,digit⟩ :=
    chooseBoundary align early (by omega : C≤x/7)
  have bd : 49 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 7 hm) div
  have b : R.s (7*B-1)=R.s (B-1)+6 := by
    rw [show 7*B-1=7*(B-1)+6 by omega]
    exact R.digit _ _ (by decide)
  have d : R.s x=R.s (x/7)+x%7 := R.s_div _
  obtain ⟨j,y,prog,lim,hit,p⟩ :=
    recover control (c:=c) (i:=i) (x:=x) hm div (Nat.dvd_mul_left_of_dvd div 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,j,y,bd,by omega,prog,lim,hit,p⟩

/-- When a target is reached at its clock or within the next two
    steps, use the local 49-row comparison unless the next target
    has already been reached. Every branch advances the clock. -/
private theorem stepSeven (co : c=4 ∨ c=7 ∨ c=8) (align : 49 ∣ C) (time : i≤C+2)
    (top : 7*C≤x) (ph : Tagged c 0 i x) :
    ∃ B j y, 49 ∣ B ∧ (7*B≤x ∨ B=C+49 ∧ j≤B+(if c=4 then 2 else 0)) ∧
      i<j ∧ j≤B+2 ∧ 7*B≤y ∧ Path c i x j y := by
  have wait {A : Nat} (div : 49 ∣ A) (early : i<A) (high : 7*A≤x) :
      ∃ B j y, 49 ∣ B ∧ (7*B≤x ∨ B=C+49 ∧ j≤B+(if c=4 then 2 else 0)) ∧
        i<j ∧ j≤B+2 ∧ 7*B≤y ∧ Path c i x j y := by
    obtain ⟨B,j,y,bd,low,g⟩ := waitSeven co div early high
    exact ⟨B,j,y,bd,.inl low,g⟩
  by_cases early : i<C
  · exact wait align early top
  have bd := Nat.dvd_add align (Nat.dvd_refl 49)
  by_cases high : 7*(C+49)≤x
  · exact wait bd (by omega) high
  have start : C+(i-C)=i := by omega
  have height : 7*C+(x-7*C)=x := Nat.add_sub_of_le top
  obtain ⟨j,y,lim,hit,p⟩ := localBlock (c:=c) co (x:=x-7*C) align (by omega : i-C≤2)
    (by rw [start,height];exact ph)
  rw [start,height] at p
  have : j≤C+49+2 := by split at lim <;> omega
  exact ⟨C+49,j,y,bd,.inr ⟨rfl,lim⟩,p.strict (by omega),by omega,by omega,p⟩

theorem reachSeven {C i x : Nat} (co : c=4 ∨ c=7 ∨ c=8) (tot : 49 ∣ T)
    (align : 49 ∣ C) (le : C≤T) (time : i≤C+2)
    (endTime : i≤T+(if c=4 then 2 else 0))
    (top : 7*C≤x) (ph : Tagged c 0 i x) :
    ∃ j y, j≤T+(if c=4 then 2 else 0) ∧ 7*T≤y ∧ Path c i x j y := by
  by_cases hit : 7*T≤x
  · exact ⟨i,x,by omega,hit,.refl _ _⟩
  obtain ⟨B,j,y,div,low,prog,lim,high,p⟩ := stepSeven co align time top ph
  have bound : B≤T := by
    obtain ⟨a,e⟩ := align
    obtain ⟨b,f⟩ := tot
    omega
  have next : j≤T+(if c=4 then 2 else 0) := by
    rcases low with small|⟨_,ok⟩
    · have : B+49≤T := by omega
      omega
    omega
  obtain ⟨k,z,t,h,q⟩ := reachSeven co tot div bound lim next high (p.tag ph)
  exact ⟨k,z,t,h,p.trans q⟩
termination_by T+2-i
decreasing_by omega

theorem four (align : 49 ∣ T) (pos : 0<T) (time : i≤2) (ph : Tagged 4 0 i x) :
    ∃ j y, j≤T+2 ∧ 7*T≤y ∧ Path 4 i x j y :=
  reachSeven (by decide : 4=4 ∨ 4=7 ∨ 4=8) align (Nat.dvd_zero _) (by omega) time
    (by simp;omega) (Nat.zero_le _) ph

theorem high (co : c=7 ∨ c=8) (align : 49 ∣ T) (pos : 0<T)
    (time : i≤10) (base : T=49 → i≤2) (ph : Tagged c 0 i x) :
    ∃ j y, j≤T ∧ 7*T≤y ∧ Path c i x j y := by
  have eq : (if c=4 then 2 else 0)=0 := if_neg (by omega)
  by_cases small : T=49
  · have r := reachSeven (.inr co) align (Nat.dvd_zero _) (by omega)
      (base small) (by omega) (Nat.zero_le _) ph
    rwa [eq,Nat.add_zero] at r
  obtain ⟨j,y,t,h,p⟩ := initial co time ph
  have r := reachSeven (.inr co) align (by decide : 49 ∣ 98) (by omega)
    (by omega : j≤98+2) (by omega) h (p.tag ph)
  rw [eq,Nat.add_zero] at r
  obtain ⟨k,z,u,a,q⟩ := r
  exact ⟨k,z,u,a,p.trans q⟩

end Classification.Seven.Fast

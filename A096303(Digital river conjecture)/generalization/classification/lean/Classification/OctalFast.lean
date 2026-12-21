import Classification.OctalFastLocal
import Classification.OctalFastWait

namespace Classification.Octal.Fast
open Ascend Envelope

variable {a C E i x : Nat}

theorem progress (ha : a=1 ∨ a=2) (endDiv : 64 ∣ E) (small : x<8*E)
    (aligned : 64 ∣ C) (time : i≤C+delay a) (high : 8*C≤x) (tag : Tagged a 4 0 i x) :
    ∃ B j y, i<j ∧ 64 ∣ B ∧ B≤E ∧ j≤B+delay a ∧ 8*B≤y ∧ Path 4 i x j y := by
  have d : 2≤delay a ∧ delay a≤4 := by unfold delay;split <;> omega
  have wait {K : Nat} (hK : 64 ∣ K) (lt : i<K) (up : 8*K≤x) :
      ∃ B j y, i<j ∧ 64 ∣ B ∧ B≤E ∧ j≤B+delay a ∧ 8*B≤y ∧ Path 4 i x j y := by
    obtain ⟨m,hm,B,j,dvd,drop,spl,lim,top,price⟩ :=
      chooseBoundary hK lt (show K≤x/8 by omega)
    have div : 64 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 8 hm) dvd
    have eq : O.s x=O.s (x/8)+x%8 := O.s_div _
    obtain ⟨t,y,prog,stop,good,path⟩ :=
      waitEight hm dvd drop spl lim (show 8*B≤x by omega) (by omega)
    exact ⟨B,t,y,prog,div,by omega,by omega,good,path⟩
  by_cases early : i<C
  · exact wait aligned early high
  have div := Nat.dvd_add aligned (Nat.dvd_refl 64)
  by_cases far : 8*(C+64)≤x
  · exact wait div (by omega) far
  have r : C+(i-C)=i := by omega
  obtain ⟨j,y,stop,top,path⟩ := localExit ha aligned (show i-C≤delay a by omega)
    high (by rw [r];exact tag)
  rw [r] at path
  have bound : C+64≤E := by
    obtain ⟨t,g⟩ := endDiv
    obtain ⟨u,h⟩ := aligned
    omega
  exact ⟨C+64,j,y,path.strict (by omega),div,bound,stop,top,path⟩

theorem attain {C i x : Nat} (ha : a=1 ∨ a=2) (endDiv : 64 ∣ E)
    (aligned : 64 ∣ C) (bound : C≤E) (time : i≤C+delay a) (high : 8*C≤x)
    (tag : Tagged a 4 0 i x) :
    ∃ j y, j≤E+delay a ∧ 8*E≤y ∧ Path 4 i x j y := by
  by_cases done : 8*E≤x
  · exact ⟨i,x,by omega,done,.refl _ _⟩
  obtain ⟨B,j,y,prog,dvd,lim,t,top,path⟩ :=
    progress ha endDiv (by omega : x<8*E) aligned time high tag
  obtain ⟨l,z,g,hit,rest⟩ := attain ha endDiv dvd lim t top ((fromPath path).tagged tag)
  exact ⟨l,z,g,hit,path.trans rest⟩
termination_by E+delay a-i
decreasing_by omega

theorem speed (ha : a=1 ∨ a=2) (endDiv : 64 ∣ E) (time : i≤delay a)
    (tag : Tagged a 4 0 i x) :
    ∃ j y, j≤E+delay a ∧ 8*E≤y ∧ Path 4 i x j y :=
  attain ha endDiv (Nat.dvd_zero _) (Nat.zero_le _) (by omega) (by omega) tag

end Classification.Octal.Fast

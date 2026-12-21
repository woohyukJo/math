import Classification.Six.Signed.Move
import Classification.Six.Signed.Interior

namespace Classification.Six.Signed

def Window (d a : Nat) := (d=1 ∧ a=2) ∨ (d=5 ∧ (a=6 ∨ a=11))

variable {k d a K e V B i j l x v : Nat} {y : Nat → Int}

/-- Clock j counted forward inside a descending word. -/
def At (y : Nat → Int) (A T j v : Nat) :=
  y (A-j)+(v:Int)+1=(T:Int)

def Outside (y : Nat → Int) (A T j : Nat) :=
  y (A-j)<0 ∨ (T:Int)≤y (A-j)

theorem Window.size (w : Window d a) (k : Nat) :
    d*6^k<a*6^k := Nat.mul_lt_mul_of_pos_right (by unfold Window at w;omega) (R.pow_pos _)

theorem atTag (hk : 259≤k) (w : Window d a) (lim : a*6^k≤B)
    (g : Frame K e (d*6^k) V B y) (time : i≤d*6^k)
    (pos : At y (a*6^k) (d*6^k) i x) : Tagged 1 1 0 i x := by
  have := w.size k
  exact wordPhase (by omega : 2≤k) (by omega : a*6^k-i+i=a*6^k) pos
    (by unfold Window at w;omega) (g.stamp _ (by omega))

theorem previousAt {A T : Nat} (h : ¬Outside y A T j) :
    ∃ u, u<T ∧ At y A T j u := by
  unfold Outside at h
  exact ⟨((T:Int)-1-y (A-j)).toNat,by omega,by unfold At;omega⟩

/-- Extract the last uninterrupted interior segment. All entries
    after the chosen initial clock follow an outside state. -/
theorem history (hk : 259≤k) (w : Window d a) (lim : a*6^k≤B)
    (g : Frame K e (d*6^k) V B y) (he : e≤1) (par : d*6^k≤K+2)
    (start : l≤j) (time : j≤d*6^k)
    (low : v<d*6^k) (pos : At y (a*6^k) (d*6^k) j v) :
    ∃ i x, l≤i ∧ i≤j ∧ At y (a*6^k) (d*6^k) i x ∧
      (i=l ∨ (l<i ∧ Outside y (a*6^k) (d*6^k) (i-1) ∧ x≤15*k)) ∧
      Inside (d*6^k) i x j v := by
  induction j generalizing v with
  | zero => exact ⟨0,v,start,by omega,pos,.inl (by omega),.refl low⟩
  | succ j ih =>
    by_cases first : l=j+1
    · exact ⟨_,v,start,Nat.le_refl _,pos,.inl first.symm,.refl low⟩
    by_cases out : Outside y (a*6^k) (d*6^k) j
    · have r := restart hk w lim g time he par out
      unfold At at pos
      exact ⟨j+1,v,start,Nat.le_refl _,pos,.inr ⟨by omega,out,by omega⟩,.refl low⟩
    obtain ⟨u,small,prev⟩ := previousAt out
    obtain ⟨i,x,lo,hi,atX,entry,path⟩ := ih (by omega) (by omega) small prev
    have s := interiorStep hk w lim g time small prev
    unfold At at pos
    exact ⟨i,x,lo,by omega,atX,entry,path.push (by omega) low⟩

end Classification.Six.Signed

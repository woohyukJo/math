import Classification.Decimal.Highest
import Classification.Decimal.Ascent
import Classification.Decimal.Fall

namespace Classification.Decimal.Ascend
variable {c C i x y E : Nat}

theorem shift {t v : Nat} (ph : allowed c (C+t) (C+v)=true) : allowed c t v=true := by
  have g : (C+t+1+8*(C+v+c))%3=(t+1+8*(v+c))%3 := by omega
  unfold allowed at *
  rw [g] at ph
  exact ph

/-- Waiting at boundaries of order at least four. -/
def LargeFall (c : Nat) :=
  ∀ {m C i x j : Nat}, 4≤m → 10^m ∣ C → D.s (C-1)+1=D.s C+9*m →
    i+1+j=C → j<10^m → C≤x → D.s C≤D.s x → Return C c 11 i x

/-- A reached aligned boundary. If the clock is already past it,
    the available carry weight controls the allowed delay. -/
def Ready (C i x : Nat) := 100 ∣ C ∧ C≤x ∧
  (i≤C ∨ ∃ K, Boundary C K ∧ 18≤K ∧ i≤C+11 ∧ (K<27 → i≤C+3) ∧ (K<36 → i≤C+4))

theorem waitStep (large : LargeFall c) (hc : 2≤c)
    (align : 100 ∣ C) (early : i<C) (high : C≤x) :
    ∃ B j y, B≤x ∧ i<j ∧ Path c i x j y ∧ Ready B j y := by
  obtain ⟨m,hm,B,t,dvd,loss,eq,lt,top,dig⟩ := chooseBoundary align early high
  have a : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) dvd
  have bd := boundary a (by omega) loss
  have wait : Return B c (if m=2 then 3 else if m=3 then 4 else 11) i x := by
    by_cases big : 4≤m
    · rw [if_neg (by omega),if_neg (by omega)]
      exact large big dvd loss eq lt top dig
    rw [show (if m=2 then 3 else if m=3 then 4 else 11)=(if m=2 then 3 else 4) by split <;> simp_all <;> omega]
    exact smallFall hc (by omega) dvd loss eq lt top dig
  obtain ⟨j,y,p,lim,high,path⟩ := wait
  refine ⟨B,j,y,top,p,path,a,high,.inr ⟨9*m,bd,by omega,?_,?_,?_⟩⟩ <;>
    (split at lim <;> first | omega | (split at lim <;> omega))

theorem atBoundary (base : 2≤c ∧ c≤5) (r : Ready C i x) (now : C≤i)
    (ph : allowed c i x=true) :
    ∃ j y, j≤C+100 ∧ C+100≤y ∧ Path c i x j y := by
  obtain ⟨align,high,time⟩ := r
  let t := i-C
  let v := x-C
  have ti : C+t=i := Nat.add_sub_of_le now
  have vx : C+v=x := Nat.add_sub_of_le high
  have loc : allowed c t v=true := shift (C:=C) (by rw [ti,vx];exact ph)
  have hit : Reaches100 c C t v := by
    rcases time with ontime|⟨K,bd,hk,lim,prompt,mid⟩
    · have bd : ∃ K, Boundary C K := by
        by_cases z : C=0
        · exact ⟨0,by rw [z];exact zero⟩
        have g := D.nextDigit (C-1)
        rw [Nat.sub_add_cancel (by omega : 1≤C)] at g
        exact ⟨D.s (C-1)+1-D.s C,boundary align (by omega) (by omega)⟩
      obtain ⟨K,b⟩ := bd
      apply lift base b _ (entry base (by omega) loc) loc
      rw [weight,if_pos (by omega)]
      omega
    exact aligned base bd hk (by omega) (by omega) (by omega) loc
  unfold Reaches100 at hit
  rw [ti,vx] at hit
  exact hit

theorem advance (base : 2≤c ∧ c≤5) (large : LargeFall c)
    (align : 100 ∣ E) (small : x<E) (r : Ready C i x) (ph : allowed c i x=true) :
    ∃ B j y, i<j ∧ j≤E ∧ Path c i x j y ∧ Ready B j y := by
  have hc := base.1
  have jump {B : Nat} (d : 100 ∣ B) (l : B<E) : B+100≤E := by
    obtain ⟨u,h⟩ := d
    obtain ⟨v,g⟩ := align
    omega
  have wait {B : Nat} (d : 100 ∣ B) (before : i<B) (hit : B≤x) :
      ∃ B j y, i<j ∧ j≤E ∧ Path c i x j y ∧ Ready B j y := by
    obtain ⟨Y,j,y,lim,p,g,h⟩ := waitStep large hc d before hit
    have := jump h.1 (by omega)
    refine ⟨Y,j,y,p,?_,g,h⟩
    rcases h.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  by_cases early : i<C
  · exact wait r.1 early r.2.1
  have d := Nat.dvd_add r.1 (Nat.dvd_refl 100)
  by_cases ahead : C+100≤x
  · apply wait d _ ahead
    rcases r.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  obtain ⟨j,y,t,high,path⟩ := atBoundary base r (by omega) ph
  have := r.2.1
  exact ⟨C+100,j,y,path.strict (by omega),Nat.le_trans t (jump r.1 (by omega)),path,
    d,high,.inl t⟩

theorem attain {C i x : Nat} (base : 2≤c ∧ c≤5) (large : LargeFall c)
    (align : 100 ∣ E) (time : i≤E) (r : Ready C i x) (ph : allowed c i x=true) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases high : E≤x
  · exact ⟨i,x,time,high,.refl _ _⟩
  obtain ⟨B,j,y,prog,lim,p,next⟩ := advance base large align (by omega) r ph
  obtain ⟨k,z,b,g,t⟩ := attain base large align lim next (p.phase ph)
  exact ⟨k,z,b,g,p.trans t⟩
termination_by E-i
decreasing_by omega

theorem lower (base : 2≤c ∧ c≤5) (large : LargeFall c) (align : 100 ∣ E)
    (positive : 0<E) (hi : i≤2) (ph : allowed c i x=true)
    (start : i=2 → 3≤c ∨ 10≤x) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  obtain ⟨j,y,t,top,path⟩ := initial base hi ph start
  rw [Nat.zero_add,Nat.zero_add] at path
  have first : Ready 100 j y := ⟨Nat.dvd_refl _,by omega,.inl (by omega)⟩
  have e := Nat.le_of_dvd positive align
  obtain ⟨k,z,b,g,p⟩ := attain base large align (by omega : j≤E) first (path.phase ph)
  exact ⟨k,z,b,g,path.trans p⟩

end Classification.Decimal.Ascend

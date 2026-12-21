import Classification.OctalHighest

namespace Classification.Octal.Ascend
variable {a c C i x j y E : Nat}

theorem Path.trans {k z : Nat} (p : Path c i x j y) (g : Path c j y k z) :
    Path c i x k z := by
  induction p with
  | refl => exact g
  | step eq _ ih => exact .step eq (ih g)

theorem Path.order (p : Path c i x j y) : i≤j := by
  induction p with
  | refl => omega
  | step => omega

theorem Path.strict (p : Path c i x j y) (chg : x<y) : i<j := by
  cases p with
  | refl => omega
  | step _ rest => exact rest.order

theorem Path.phase (p : Path c i x j y) (base : Case a c)
    (ph : allowed a c i x=true) : allowed a c j y=true := by
  induction p with
  | refl => exact ph
  | step e _ ih => exact ih (nextPhase base ph e)

theorem shift {t v : Nat} (ph : allowed a c (C+t) (C+v)=true) : allowed a c t v=true := by
  have g : (C+t+1+6*(C+v+c))%7=(t+1+6*(v+c))%7 := by omega
  unfold allowed at *
  rw [g] at ph
  exact ph

/-- Waiting at boundaries of order at least four. -/
def LargeFall (c : Nat) :=
  ∀ {m C i x j : Nat}, 4≤m → 8^m ∣ C → O.s (C-1)+1=O.s C+7*m →
    i+1+j=C → j<8^m → C≤x → O.s C≤O.s x → Return C c 9 i x

/-- A reached aligned boundary. If the clock is already past it,
    the available carry weight controls the allowed delay. -/
def Ready (C i x : Nat) := 64 ∣ C ∧ C≤x ∧
  (i≤C ∨ ∃ K, Boundary C K ∧ 14≤K ∧ i≤C+9 ∧ (K<21 → i≤C+3))

theorem waitStep (large : LargeFall c) (hc : 1≤c)
    (align : 64 ∣ C) (early : i<C) (high : C≤x) :
    ∃ B j y, B≤x ∧ i<j ∧ Path c i x j y ∧ Ready B j y := by
  obtain ⟨m,hm,B,t,dvd,loss,eq,lt,top,dig⟩ := chooseBoundary align early high
  have a : 64 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 8 hm) dvd
  have bd := boundary a (by omega) loss
  have wait : Return B c (if m=2 then 3 else 9) i x := by
    by_cases big : 4≤m
    · rw [if_neg (by omega)]
      exact large big dvd loss eq lt top dig
    obtain ⟨j,y,p,u,g,h⟩ := smallFall hc (by omega) dvd loss eq lt top dig
    exact ⟨j,y,p,by by_cases w : m=2 <;> simp [w] at u ⊢ <;> omega,g,h⟩
  obtain ⟨j,y,p,lim,high,path⟩ := wait
  refine ⟨B,j,y,top,p,path,a,high,.inr ⟨7*m,bd,by omega,?_,?_⟩⟩ <;>
    split at lim <;> omega

theorem atBoundary (base : Case a c) (r : Ready C i x) (now : C≤i)
    (ph : allowed a c i x=true) :
    ∃ j y, j≤C+64 ∧ C+64≤y ∧ Path c i x j y := by
  obtain ⟨align,high,time⟩ := r
  let t := i-C
  let v := x-C
  have ti : C+t=i := Nat.add_sub_of_le now
  have vx : C+v=x := Nat.add_sub_of_le high
  have loc : allowed a c t v=true := shift (C:=C) (by rw [ti,vx];exact ph)
  have hit : Reaches64 c C t v := by
    rcases time with ontime|⟨K,bd,hk,lim,prompt⟩
    · have bd : ∃ K, Boundary C K := by
        by_cases z : C=0
        · exact ⟨0,by rw [z];exact zero⟩
        have g := O.nextDigit (C-1)
        rw [Nat.sub_add_cancel (by omega : 1≤C)] at g
        exact ⟨O.s (C-1)+1-O.s C,boundary align (by omega) (by omega)⟩
      obtain ⟨K,b⟩ := bd
      apply lift base b _ (entry base (by omega) loc) loc
      rw [weight,if_pos (by omega)]
      omega
    exact aligned base bd hk (by omega) (by omega) loc
  unfold Reaches64 at hit
  rw [ti,vx] at hit
  exact hit

theorem advance (base : Case a c) (large : LargeFall c)
    (align : 64 ∣ E) (small : x<E) (r : Ready C i x) (ph : allowed a c i x=true) :
    ∃ B j y, i<j ∧ j≤E ∧ Path c i x j y ∧ Ready B j y := by
  have hc : 1≤c := by have := base.base;have := base.coeff;omega
  have jump {B : Nat} (d : 64 ∣ B) (l : B<E) : B+64≤E := by
    obtain ⟨u,h⟩ := d
    obtain ⟨v,g⟩ := align
    omega
  have wait {B : Nat} (d : 64 ∣ B) (before : i<B) (hit : B≤x) :
      ∃ B j y, i<j ∧ j≤E ∧ Path c i x j y ∧ Ready B j y := by
    obtain ⟨Y,j,y,lim,p,g,h⟩ := waitStep large hc d before hit
    have := jump h.1 (by omega)
    refine ⟨Y,j,y,p,?_,g,h⟩
    rcases h.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  by_cases early : i<C
  · exact wait r.1 early r.2.1
  have d := Nat.dvd_add r.1 (Nat.dvd_refl 64)
  by_cases ahead : C+64≤x
  · apply wait d _ ahead
    rcases r.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  obtain ⟨j,y,t,high,path⟩ := atBoundary base r (by omega) ph
  have := r.2.1
  exact ⟨C+64,j,y,path.strict (by omega),Nat.le_trans t (jump r.1 (by omega)),path,
    d,high,.inl t⟩

theorem attain {C i x : Nat} (base : Case a c) (large : LargeFall c)
    (align : 64 ∣ E) (time : i≤E) (r : Ready C i x) (ph : allowed a c i x=true) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases high : E≤x
  · exact ⟨i,x,time,high,.refl _ _⟩
  obtain ⟨B,j,y,prog,lim,p,next⟩ := advance base large align (by omega) r ph
  obtain ⟨k,z,b,g,t⟩ := attain base large align lim next (p.phase base ph)
  exact ⟨k,z,b,g,p.trans t⟩
termination_by E-i
decreasing_by omega

theorem lower (base : Case a c) (large : LargeFall c) (align : 64 ∣ E)
    (positive : 0<E) (hi : i≤2) (ph : allowed a c i x=true)
    (start : i=2 → c=a+1 ∨ 10≤x) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  obtain ⟨j,y,t,top,path⟩ := initial base hi ph start
  rw [Nat.zero_add,Nat.zero_add] at path
  have first : Ready 64 j y := ⟨Nat.dvd_refl _,by omega,.inl (by omega)⟩
  have e := Nat.le_of_dvd positive align
  obtain ⟨k,z,b,g,p⟩ := attain base large align (by omega : j≤E) first (path.phase base ph)
  exact ⟨k,z,b,g,path.trans p⟩

end Classification.Octal.Ascend

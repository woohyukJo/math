import Classification.OctalSpeed
namespace Classification.Octal.Speed
open Ascend

variable {C B c b i x j y k h a T E : Nat}

/-- Translate clock and position simultaneously. The last output
    may escape the suffix. Only earlier inputs use digit separation. -/
theorem translate (price : b+O.s C=c+O.s B)
    (clock : ∀ t<T, O.s (C+t)=O.s C+O.s t)
    (position : ∀ z<E, O.s (B+z)=O.s B+O.s z)
    (p : Path b i x j y) (limit : j≤T) (high : E≤y) :
    ∃ l z, l≤C+T ∧ B+E≤z ∧ Path c (C+i) (B+x) l z := by
  induction p with
  | refl => exact ⟨_,_,Nat.add_le_add_left limit _,Nat.add_le_add_left high _,.refl _ _⟩
  | @step i x y j z eq tail ih =>
    have := tail.order
    by_cases done : E≤x
    · exact ⟨C+i,B+x,by omega,by omega,.refl _ _⟩
    obtain ⟨l,w,lim,top,r⟩ := ih limit high
    refine ⟨l,w,lim,top,.step (y:=B+y) ?_ r⟩
    rw [clock _ (by omega),position _ (by omega)]
    omega

theorem sevenSum (p : Nat) : O.s (7*8^p)=7 := by
  have g : O.s (7*8^p+0)=O.s 7+O.s 0 := O.prefixSum 7 p 0 (O.pow_pos p)
  simpa only [Nat.add_zero,O.s_zero,show O.s 7=7 from O.small 7 (by decide)] using g

theorem beforeSeven (p : Nat) : O.s (7*8^p-1)=7*p+6 := by
  have s : 0<8^p := O.pow_pos _
  have f : O.s (6*8^p+(8^p-1))=O.s 6+O.s (8^p-1) :=
    O.prefixSum 6 p _ (by change _<8^p;omega)
  have g : O.s (8^p-1-0)+O.s 0=7*p := O.complement p 0 s
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at g
  rw [show 7*8^p-1=6*8^p+(8^p-1) by omega,f,g,show O.s 6=6 from O.small 6 (by decide)]
  omega

theorem overSeven (price : 8≤c+7-O.s C) (big : 3≤k)
    (div : 8^k ∣ C) (time : i≤9) (top : 7*8^(k+1)≤x) :
    ∃ j y, j≤C+8^k ∧ 8^(k+2)≤y ∧ Path c (C+i) x j y := by
  obtain ⟨j,y,lim,large,p⟩ := speedEight price big time (x-7*8^(k+1))
  have h : 8*8^k=8^(k+1) := Nat.pow_succ'.symm
  rw [h] at large
  have e : (c+7-O.s C)+O.s C=c+O.s (7*8^(k+1)) := by rw [sevenSum];omega
  obtain ⟨l,z,hz,up,r⟩ := translate e (fun _ => prefixDigits div)
    (fun _ => prefixDigits (Nat.dvd_mul_left _ 7)) p lim large
  rw [Nat.add_sub_of_le top] at r
  rw [show 8^(k+2)=8*8^(k+1) from Nat.pow_succ']
  exact ⟨l,z,hz,by omega,r⟩

theorem shortDigits (hh : 64≤h) (small : x≤49*h) : O.s x≤h := by
  let p := h/7-1
  have g : 300*p+600<8^p := Reverse.growth O p (by unfold p;omega)
  have bound : x<8^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : O.s x≤7*(p+1) := O.lowDigits (p+1) x bound
  unfold p at *;omega

theorem approachSeven (hh : 64≤h) (c : Nat) (near : 7*8^(h-1)≤x+49*h+1) :
    ∃ i z, i≤9 ∧ 7*8^(h-1)≤z ∧ Path c 0 x i z := by
  let Q := 8^(h-1)
  have big : 300*(h-1)+600<Q := Reverse.growth O _ (by omega)
  suffices go : ∀ n i z, i+n=9 → 7*Q≤z+49*h+1 → 7*Q≤z+n*(6*h-8) →
      ∃ j y, j≤9 ∧ 7*Q≤y ∧ Path c i z j y from go 9 0 x rfl near (by change 7*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 7*Q≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 7*Q-1-z
    have hr : r≤49*h := by unfold r;omega
    have d := shortDigits hh hr
    have e := leftDigits (m:=h-1) (Nat.dvd_mul_left Q 7)
      (by omega : 0<7*Q) (show r<Q by omega)
    rw [show 7*Q-1-r=z by unfold r;omega] at e
    have : O.s (7*Q-1)=7*(h-1)+6 := beforeSeven _
    have : O.s i≤7 := O.lowInclusive (u:=1) (by decide) (by change i≤8;omega)
    let w := z+O.s z+c-O.s i
    have eq : w+O.s i=z+O.s z+c := by unfold w;omega
    have : z+(6*h-8)≤w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

theorem burst (hh : 64≤h) (a : Nat) : GateBound.Burst a h := by
  intro x _ near _
  obtain ⟨i,z,time,high,p⟩ := approachSeven hh (a+1) near
  rw [show h-1=h-2+1 by omega] at high
  obtain ⟨j,y,hj,top,path⟩ := overSeven (C:=0) (k:=h-2) (c:=a+1)
    (by rw [O.s_zero];omega) (by omega) (Nat.dvd_zero _) time high
  rw [Nat.zero_add] at path
  rw [Nat.zero_add] at hj
  rw [Nat.sub_add_cancel (by omega : 2≤h)] at top
  exact ⟨j,y,by omega,top,p.trans path⟩

end Classification.Octal.Speed

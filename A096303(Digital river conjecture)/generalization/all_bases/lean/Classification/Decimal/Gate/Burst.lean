import Classification.Decimal.Gate.Speed
namespace Classification.Decimal.Speed
open Ascend

variable {C B c b i x j y k h T E : Nat}

/-- Translate clock and position simultaneously. The last output
    may escape the suffix. Only earlier inputs use digit separation. -/
theorem translate (price : b+D.s C=c+D.s B)
    (clock : ∀ t<T, D.s (C+t)=D.s C+D.s t)
    (position : ∀ z<E, D.s (B+z)=D.s B+D.s z)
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

theorem nineSum (p : Nat) : D.s (9*10^p)=9 := by
  have g : D.s (9*10^p+0)=D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9=9 from D.small 9 (by decide)] using g

theorem beforeNine (p : Nat) : D.s (9*10^p-1)=9*p+8 := by
  have s : 0<10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1))=D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _<10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0=9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1=8*10^p+(10^p-1) by omega,f,g,show D.s 8=8 from D.small 8 (by decide)]
  omega

theorem overNine (price : 10≤c+9-D.s C) (big : 3≤k)
    (div : 10^k ∣ C) (time : i≤11) (top : 9*10^(k+1)≤x) :
    ∃ j y, j≤C+10^k ∧ 10^(k+2)≤y ∧ Path c (C+i) x j y := by
  obtain ⟨j,y,lim,large,p⟩ := speedTen price big time (x-9*10^(k+1))
  have h : 10*10^k=10^(k+1) := Nat.pow_succ'.symm
  rw [h] at large
  have e : (c+9-D.s C)+D.s C=c+D.s (9*10^(k+1)) := by rw [nineSum];omega
  obtain ⟨l,z,hz,up,r⟩ := translate e (fun _ => prefixDigits div)
    (fun _ => prefixDigits (Nat.dvd_mul_left _ 9)) p lim large
  rw [Nat.add_sub_of_le top] at r
  rw [show 10^(k+2)=10*10^(k+1) from Nat.pow_succ']
  exact ⟨l,z,hz,by omega,r⟩

theorem shortDigits (hh : 64≤h) (small : x≤81*h) : D.s x≤h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega

theorem approachNine (hh : 64≤h) (c : Nat) (near : 9*10^(h-1)≤x+81*h+1) :
    ∃ i z, i≤11 ∧ 9*10^(h-1)≤z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600<Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n=11 → 9*Q≤z+81*h+1 → 9*Q≤z+n*(8*h-10) →
      ∃ j y, j≤11 ∧ 9*Q≤y ∧ Path c i z j y from go 11 0 x rfl near (by change 9*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 9*Q≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 9*Q-1-z
    have hr : r≤81*h := by unfold r;omega
    have d := shortDigits hh hr
    have e := leftDigits (m:=h-1) (Nat.dvd_mul_left Q 9)
      (by omega : 0<9*Q) (show r<Q by omega)
    rw [show 9*Q-1-r=z by unfold r;omega] at e
    have : D.s (9*Q-1)=9*(h-1)+8 := beforeNine _
    have : D.s i≤9 := D.lowInclusive (u:=1) (by decide) (by change i≤10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i=z+D.s z+c := by unfold w;omega
    have : z+(8*h-10)≤w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

theorem burst (hh : 64≤h) (near : 9*10^(h-1)≤x+81*h+1) :
    ∃ j y, j≤10^(h-2) ∧ 10^h≤y ∧ Path 3 0 x j y := by
  obtain ⟨i,z,time,high,p⟩ := approachNine hh 3 near
  rw [show h-1=h-2+1 by omega] at high
  obtain ⟨j,y,hj,top,path⟩ := overNine (C:=0) (k:=h-2) (c:=3)
    (by rw [D.s_zero];omega) (by omega) (Nat.dvd_zero _) time high
  rw [Nat.zero_add] at path
  rw [Nat.zero_add] at hj
  rw [Nat.sub_add_cancel (by omega : 2≤h)] at top
  exact ⟨j,y,hj,top,p.trans path⟩

end Classification.Decimal.Speed

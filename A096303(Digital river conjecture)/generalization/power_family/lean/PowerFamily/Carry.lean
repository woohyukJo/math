import PowerFamily.CarryEnd
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem beforeCarry {k p C l U t j u : Nat} {v : Nat → Nat} {f : Nat → Nat}
    (hp : R.s (p+1)=R.s p+1) (hc : C=(p+1)*b^k)
    (hs : R.Follows v l) (hl : l≤t) (ht : t+j=C) (bound : C≤v t+f j)
    (al : R.EqD (v t) t) (size : ∀ i≤j, f i ≤ U)
    (step : ∀ i<j, ∀ x<f (i+1), R.EqD x i → R.F x≤f i+R.s i)
    (room : U+1≤b^k) (digits : ∀ x<U, R.s x ≤ D*u)
    (gap : U≤(D-1)*(D*(k-u))) (short : u≤k) (len : D≤b^k) :
    R.Recovered v t (C+b^k) := by
  induction j generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    have := size 0 (by omega)
    exact R.carryEnd hp hc hs hl (by omega) al room digits gap short len
  | succ j ih =>
    by_cases met : t≤v t
    · exact R.finishAt (by omega) met
    have lo := size (j+1) (by omega)
    have hi := size j (by omega)
    have eq : C=p*b^k+b^k := by rw [hc,Nat.succ_mul]
    have a := R.leftDigits (p:=p) (k:=k) (t:=v t) (by omega) (by omega)
    have d := R.leftDigits (p:=p) (k:=k) (t:=t) (by omega) (by omega)
    rw [← hc] at a d
    rw [show C-1-t=j by omega] at d
    let x := C-1-v t
    have ph : R.EqD x j := by
      obtain ⟨n,e⟩ := al
      exact ⟨-n,by rw [Int.mul_neg]; unfold x;omega⟩
    have bnd := step j (by omega) x (by unfold x;omega) ph
    unfold F x at bnd
    have e : C+R.s t ≤ R.F (v t)+1+f j := by unfold F;omega
    have safe : R.s t ≤ R.F (v t)+1 := by omega
    exact R.back safe (ih (t:=t+1) (by omega) (by omega) (by rw [hs t hl];omega)
      (R.nextAligned hs hl al safe) (fun i a => size i (by omega)) (fun i a => step i (by omega)))

theorem largeLoss {k p C l t j : Nat} {v : Nat → Nat} (hk : 4≤k)
    (hp : R.s (p+1)=R.s p+1) (hc : C=(p+1)*b^k)
    (hs : R.Follows v l) (hl : l≤t) (ht : t+j=C) (bound : C≤v t+D*k)
    (al : R.EqD (v t) t) : R.Recovered v t (C+b^k) := by
  obtain ⟨U,u,g⟩ := R.guards k hk
  obtain ⟨f,hf⟩ := g.rev (-1) (by decide)
  have pos := R.dPos
  have e := R.base
  have len : D ≤ b^k := by
    have := R.pow_mono (by omega : 1≤k)
    rw [Nat.pow_one] at this
    omega
  have hU : 0<U := by
    have := Nat.mul_pos pos (by omega : 0<k)
    have := hf 0
    omega
  apply R.beforeCarry (f:=fun i => f i+1) hp hc hs hl ht _ al _ _ g.room g.digits g.gap g.short len
  · have := (hf j).1;dsimp only;omega
  · intro i _
    dsimp only
    have := (hf i).2.1
    omega
  intro i _ x hx a
  dsimp only at hx ⊢
  have := (hf i).2.2 x (by omega) (fun _ => by rw [show (i:Int)-(-1)-1=i by omega];exact a)
  omega

theorem smallLoss {p C l t j : Nat} {v : Nat → Nat} (hp : R.s (p+1)=R.s p+1)
    (hc : C=(p+1)*b^3) (hs : R.Follows v l) (hl : l≤t) (ht : t+j=C)
    (bound : t≤v t+D) (al : R.EqD (v t) t) (hj : j<D) :
    R.Recovered v t (C+b^3) := by
  let f := fun i : Nat => if i=0 then 2*D else D+i
  have d := R.low
  have q := R.base
  have m := R.squareLarge
  have g := R.Blarge
  change 17*R.M≤b^3 at g
  apply R.beforeCarry (U:=2*D) (u:=2) (f:=f) hp hc hs hl ht _ al _ _ (by omega) _ _ (by omega) (by omega)
  · unfold f; split <;> omega
  · intro i hi;unfold f;split <;> omega
  · intro i hi x hx a
    unfold f at *
    rw [if_neg (by omega : i+1≠0)] at hx
    have p : R.EqD x ((D+i:Nat):Int) := by
      obtain ⟨n,e⟩ := a
      exact ⟨n-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
    have l := R.monotone p (by omega) (by omega)
    rw [R.small i (by omega)]
    by_cases z : i=0
    · subst i;rw [if_pos rfl]
      unfold F at l ⊢
      rw [Nat.add_zero,R.small D (by omega)] at l
      omega
    rw [if_neg z]
    have bnd := R.digit 1 (i-1) (by omega)
    rw [Nat.mul_one,show b+(i-1)=D+i by omega,R.small 1 (by omega)] at bnd
    unfold F at *
    omega
  · intro x hx;have := R.under2D x (by omega);omega
  have := Nat.mul_le_mul_right D (show 2≤D-1 by omega)
  rw [show 3-2=1 by decide,Nat.mul_one]
  omega

end PowerFamily.Radix

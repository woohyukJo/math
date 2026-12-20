import ZeroCycle.Short.Translate
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem translatedGap {h A Q : Nat} (hh : 10000≤h) (hq : Q=b^(h-1)) (ha : A=D*Q+Q)
    {v : Nat → Nat} (n : R.Neutral A v) :
    2*v Q+b^(h-3)≤2*(D*Q) := by
  let N := b^(h-2)
  let C := D*N
  let L := (D-1)*Q
  have e : C+N=Q := by
    unfold C N
    rw [← R.prefixPower,show h-2+1=h-1 by omega,hq]
  have d := R.low
  have a := R.base
  have big := R.exponentBound
  have g : L+Q=D*Q := by unfold L;rw [← Nat.succ_mul,show (D-1).succ=D by omega]
  have p : N≤C := Nat.le_mul_of_pos_left _ R.dPos
  have time : b≤N := by simpa [N] using R.pow_mono (by omega : 1≤h-2)
  have l : Q<A := by have := Nat.mul_le_mul_right Q d;omega
  let x := fun i => (v (C+i):Int)-L-C
  have bound (i : Nat) (hi : i≤N) : v (C+i)<L+(C+i) :=
    R.belowTranslate hq ha rfl (by omega) n _ (by omega)
  have cost (i : Nat) (hi : i<N) : R.s (C+i)=D+R.s i := by
    unfold C N
    rw [R.prefixSum _ _ _ hi,R.small D (by omega)]
  have lag : R.Lag (h-2) x := by
    constructor
    · intro i hi
      have := bound i hi
      unfold x;omega
    · intro i hi lo
      change i<N at hi
      have t := R.translateStep hq ha (L:=L) rfl n (C+i) (by omega) (by unfold x at *;omega)
      have y := bound i (by omega)
      have eq := cost (x i).toNat (by unfold x;omega)
      rw [show C+(x i).toNat=v (C+i)-L by unfold x at *;omega] at eq
      rw [cost _ hi] at t
      unfold F x at *
      rw [← Nat.add_assoc]
      omega
    · intro i hi lo
      change i<N at hi
      have t := n.2 (C+i) (by omega)
      rw [cost _ hi] at t
      unfold F at t
      unfold x at *
      rw [← Nat.add_assoc]
      by_cases low : v (C+i)<L
      · have m := R.digitUnder (d:=D-1) (k:=h-1) (x:=v (C+i)) (by omega) (by rw [← hq];exact low)
        rw [show h-1=h-2+1 by omega,Nat.mul_succ] at m
        omega
      have c := R.translateStep hq ha (L:=L) rfl n (C+i) (by omega) (by omega)
      have m := R.digitUnder (d:=D) (k:=h-2) (x:=v (C+i)-L) (by omega)
        (by change _<C;omega)
      rw [cost _ hi] at c
      unfold F at c
      omega
    intro i hi _
    change i≤N at hi
    obtain ⟨m,t⟩ := R.translateAlign hq (L:=L) rfl n (C+i) (by omega) (by omega)
    exact ⟨m,by unfold x;omega⟩
  have z := R.lagCap (by omega) lag
  change 2*((v (C+N):Int)-L-C)+_≤2*(N:Int) at z
  rw [e,show h-2-1=h-3 by omega] at z
  omega

end ZeroCycle.Short.Radix

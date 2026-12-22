import Quaternary.Stride.First
namespace Quaternary.Stride

theorem prepBound {k P K e T : Nat} (hk : 250≤k) (hp : P=4^k)
    (hK : 3*P-2≤K) (hu : K≤3*P) (he : e≤1) (ht : 5*P<T)
    {y : Nat → Int} (tr : Trace K e T y) (chi : ∀ i≤T, Chi i (y i))
    (lb : ∀ i≤T, -((K/2:Nat):Int) ≤ y i) :
    (P:Int) ≤ 32*y (4*P) := by
  let d := 9*L k
  have t := twice (by omega : 1≤k)
  have ev : d%2=0 := by unfold d; rw [Nat.mul_mod,evenL (by omega : 1≤k)]
  have de : 2*d=9*P := by unfold d;omega
  have p := lin40 k (by omega)
  let v := fun i => (P:Int)-1-y (d-i)
  have cost (i : Nat) (hi : 2*i<P) : rho (d-1-i)+rho i=3*k+1 := by
    have b := comp (by omega : 1≤k) (i:=i) (by omega)
    have a := splitRho (by omega : 1≤k) (i:=L k-1-i) (by omega) 8
    rw [show 8*L k+(L k-1-i)=d-1-i by omega,
      show s 8=2 by rw [← Quaternary.Base.ds_eq];decide +kernel] at a
    omega
  have step (i : Nat) (hi : 2*i<P) : v (i+1)=(P:Int)-1-update K e (d-1-i) (y (d-i)) := by
    unfold v
    rw [show d-(i+1)=d-1-i by omega,tr _ (by omega),show d-1-i+1=d-i by omega]
  have track : Track k P v := by
    constructor
    · intro i _ hi l r
      have b := cost i hi
      have a := s_compl k (v i).toNat (by unfold v at *;omega)
      rw [show 4^k-1-(v i).toNat=(y (d-i)).toNat by unfold v at *;omega] at a
      rw [step i hi]
      unfold v update F at *
      rw [if_pos (by omega : 0≤y (d-i))]
      omega
    · intro i hi l
      exact phase hp ev (Or.inl (by omega)) (by omega) (chi _ (by omega)) l
    · intro i hi b
      have := cost i hi
      rw [step i hi]
      unfold v at b
      unfold update
      rw [if_pos (by omega : 0≤y (d-i))]
      omega
    intro i hi b
    have l := (lowTrace hk he hp hK hu ht tr lb (d-i) (by omega)).1
    have := s_le_of_lt_pow k (-1-y (d-i)).toNat (by omega)
    have := s_le_of_lt_pow (k+2) (2*(d-1-i+e)) (by rw [Nat.pow_add];omega)
    rw [step i hi]
    unfold v at b
    unfold update rho
    rw [if_neg (by omega : ¬0≤y (d-i))]
    omega
  have last : v (L k)<P := by
    have z := (lowTrace hk he hp hK hu ht tr lb (4*P) (by omega)).2
    have a := chi (4*P) (by omega)
    rw [show rho (4*P)=2 by
      unfold rho
      rw [show 2*(4*P)=8*4^k+0 by omega,s_prefix 8 k 0 (by omega),s_zero]
      rw [← Quaternary.Base.ds_eq];decide +kernel] at z
    unfold Chi at a
    unfold v
    rw [show d-L k=4*P by omega]
    have := digitMod P
    have : s P=1 := hp.symm ▸ powSum k
    omega
  have b := firstExit hk hp track last
  unfold v at b
  rw [show d-L k=4*P by omega] at b
  omega
end Quaternary.Stride

import Quaternary.Stride.Prep
namespace Quaternary.Stride

structure Active (k M : Nat) (v : Nat → Int)  : Prop extends Track k M v where
  over : ∀ i, 2*i<M → v i<0 → v (i+1)+rho i+F (-1-v i).toNat=3*(k:Int)-1

theorem trackBounds {k K e M P T Q : Nat} (hk : 250 ≤ k) (hp : P=4^k) (hM : M=3*P)
    (hK : M-2 ≤ K) (hu : K ≤ M) (he : e ≤ 1) (ht : 5*P < T) (hq : Q < P)
    {y : Nat → Int} (tr : Trace K e T y) (chi : ∀ i≤T, Chi i (y i))
    (ub : ∀ i ≤ T, y i ≤ ((M:Nat):Int)+Q) (lb : ∀ i ≤ T, -((K/2:Nat):Int) ≤ y i) :
    Active k M (fun i => (M:Int)-1-y (4*P-i)) := by
  have power := linear k (by omega)
  let v := fun i => y (4*P-i)
  have hs (i : Nat) (hi : 2*i<M) : v (i+1)=update K e (4*P-1-i) (v i) := by
    unfold v
    rw [show 4*P-(i+1)=4*P-1-i by omega,tr _ (by omega),show 4*P-1-i+1=4*P-i by omega]
  have cost (i : Nat) (hi : 2*i<M) : rho (4*P-1-i)+rho i = 3*k+3 := by
    have b := rhoComplement (k+1) i (by rw [Nat.pow_succ];omega)
    rw [show 4^(k+1)=4*P by rw [Nat.pow_succ];omega] at b
    omega
  let w := fun i => (M:Int)-1-v i
  have over (i : Nat) (hi : 2*i<M) (h : w i<0) :
      w (i+1)+rho i+F (-1-w i).toNat=3*(k:Int)-1 := by
    have l : v i≤(M:Int)+Q := ub _ (by omega)
    have d' := s_prefix 3 k (-1-w i).toNat (by unfold w at *;omega)
    rw [show 3*4^k+(-1-w i).toNat=(v i).toNat by unfold w at *;omega,small 3 (by decide)] at d'
    have c := cost i hi
    unfold w at *
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  refine ⟨?_,over⟩
  change Track k M w
  constructor
  · intro i _ hi hl hr
    have b := (doubleBlock k (w i).toNat (by omega)).1
    rw [show 3*4^k-1-(w i).toNat=(v i).toNat by unfold w at *;omega] at b
    have t := cost i hi
    unfold w at *
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · intro i hi l
    exact phase hp (d:=4*P) (by omega) (Or.inr (by omega)) (by omega) (chi _ (by omega)) l
  · intro i hi h;have := over i hi h;omega
  intro i hi h
  have l : -(3*(k:Int)+6)≤ v i :=
    (lowTrace hk he hp (by omega) (by omega) ht tr lb (4*P-i) (by omega)).1
  have a := s_le_of_lt_pow (k+2) (2*(4*P-1-i+e)) (by rw [Nat.pow_add];omega)
  have c := s_le_of_lt_pow k (-1-v i).toNat (by omega)
  unfold w at *
  rw [hs i hi]
  unfold update rho
  rw [if_neg (by omega : ¬0 ≤ v i)]
  omega

end Quaternary.Stride

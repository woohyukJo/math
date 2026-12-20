import Quaternary.Sharp
import Quaternary.Checkpoint
namespace Quaternary

structure Track (k M : Nat) (v : Nat → Int) : Prop where
  diag : Diag v 0 M
  last : v M ≤ M
  above : ∀ i < M, v i < 0 →
    v (i+1) + s i + F (-1-v i).toNat = 3*(k:Int)-1
  reset : ∀ i < M, (M:Int) ≤ v i → 1 ≤ v (i+1) ∧ v (i+1) ≤ 12*(k:Int)

theorem trackBounds {k K e M d P T Q : Nat} (hk : 250 ≤ k) (hp : P=4^k) (hM : M=3*P)
    (hK : M-1 ≤ K) (hu : K ≤ M) (he : e ≤ 1)
    (hd : d = 4*P ∨ d = 7*P) (ht : 7*P < T) (hq : Q < P)
    {y : Nat → Int} (tr : Trace K e T y)
    (ub : ∀ i ≤ T, y i ≤ ((M:Nat):Int)+Q) (lb : ∀ i ≤ T, -((K/2:Nat):Int) ≤ y i) :
    Track k M (fun i => (M:Int)-1-y (d-i)) := by
  have power := linear k (by omega)
  let v := fun i => y (d-i)
  have hs (i : Nat) (hi : i<M) : v (i+1)=update K e (d-1-i) (v i) := by
    unfold v
    rw [show d-(i+1)=d-1-i by omega,tr _ (by omega),show d-1-i+1=d-i by omega]
  have lower (i : Nat) (hi : i≤M) : -(3*(k:Int)+6) ≤ v i :=
    (lowTrace hk he hp (by omega) (by omega) ht tr lb (d-i) (by omega)).1
  have upper (i : Nat) (hi : i≤M) : v i ≤ (M:Int)+Q := ub _ (by omega)
  have cost (i : Nat) (hi : i < M) : s (d-1-i)+s i = 3*k+3 := by
    have b := doubleBlock k i (by omega)
    subst P
    rcases hd with l|l <;> rw [l] <;> omega
  have cost' (i : Nat) (hi : i < M) : s (d-1-i+e) ≤ 3*k+6 :=
    s_le_of_lt_pow (k+2) _ (by rw [Nat.pow_add]; omega)
  change Track k M (fun i => (M:Int)-1-v i)
  constructor
  · intro i _ hi hl hr
    dsimp only at *
    have b := (doubleBlock k ((M:Int)-1-v i).toNat (by omega)).1
    rw [show 3*4^k-1-((M:Int)-1-v i).toNat=(v i).toNat by omega] at b
    have t := cost i hi
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · have l := lowTrace hk he hp (by omega) (by omega) ht tr lb (d-M) (by omega)
    have a : s (d-M)=1 := by
      rcases hd with l|l
      · rw [show d-M=4^k by omega,powSum]
      rw [show d-M=4^(k+1) by rw [Nat.pow_succ];omega,powSum]
    have b := l.2 a
    change -1 ≤ v M at b
    omega
  · intro i hi h
    dsimp only at *
    have l := upper i (by omega)
    let z := (-1-((M:Int)-1-v i)).toNat
    have d' := s_prefix 3 k z (by unfold z; omega)
    rw [show 3*4^k+z=(v i).toNat by unfold z; omega, small 3 (by decide)] at d'
    unfold z at d'
    have c := cost i hi
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · intro i hi h
    dsimp only at *
    have l := lower i (by omega)
    have a := cost' i hi
    have b := s_pos (d-1-i+e) (by omega)
    have c := s_le_of_lt_pow k (-1-v i).toNat (by omega)
    rw [hs i hi]
    unfold update
    rw [if_neg (by omega : ¬0 ≤ v i)]
    omega

end Quaternary

import Nonary.Align
import Nonary.Checkpoint
namespace Nonary

structure Track (k M : Nat) (v : Nat → Int) : Prop where
  diag : Diag v 0 M
  align : ∀ i ≤ M, Aligned i (v i)
  last : v M ≤ M
  above : ∀ i < M, v i < 0 →
    v (i+1) + s i + F (-1-v i).toNat = 8*(k:Int)-1
  reset : ∀ i < M, (M:Int) ≤ v i → 1 ≤ v (i+1) ∧ v (i+1) ≤ 24*(k:Int)

theorem trackBounds {k K e M d P T Q : Nat} (hk : 800 ≤ k) (hp : P=9^k) (hM : M=8*P)
    (he : e ≤ 1)
    (hd : d = 9*P ∨ d = 17*P) (ht : 17*P+3 ≤ T) (al : K+1=M+e) (hq : Q < P)
    {y : Nat → Int} (tr : Trace K e T y)
    (ub : ∀ i ≤ T, y i ≤ ((M:Nat):Int)+Q) (lb : ∀ i ≤ T, -((K/2:Nat):Int) ≤ y i) :
    Track k M (fun i => (M:Int)-1-y (d-i)) := by
  have power := linear k (by omega)
  let v := fun i => y (d-i)
  have hs (i : Nat) (hi : i<M) : v (i+1)=update K e (d-1-i) (v i) := by
    unfold v
    rw [show d-(i+1)=d-1-i by omega,tr _ (by omega),show d-1-i+1=d-i by omega]
  have lower (i : Nat) (hi : i≤M) : -(8*(k:Int)+16) ≤ v i :=
    (lowTrace hk he hp (by omega) (by omega) (by omega) tr lb (d-i) (by omega)).1
  have upper (i : Nat) (hi : i≤M) : v i ≤ (M:Int)+Q := ub _ (by omega)
  have cost (i : Nat) (hi : i < M) : s (d-1-i)+s i = 8*k+8 := by
    have b := doubleBlock k i (by omega)
    subst P
    rcases hd with l|l <;> rw [l] <;> omega
  have cost' (i : Nat) (hi : i < M) : s (d-1-i+e) ≤ 8*k+16 :=
    s_le_of_lt_pow (k+2) _ (by rw [Nat.pow_add]; omega)
  change Track k M (fun i => (M:Int)-1-v i)
  constructor
  · intro i _ hi hl hr
    dsimp only at *
    have b := (doubleBlock k ((M:Int)-1-v i).toNat (by omega)).1
    rw [show 8*9^k-1-((M:Int)-1-v i).toNat=(v i).toNat by omega] at b
    have t := cost i hi
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · intro i hi
    unfold v
    rw [hM,hp]
    exact alignedWord (k := k) (by omega) tr d (by omega) (by omega) i (by omega)
  · have l := lowTrace hk he hp (by omega) (by omega) (by omega) tr lb (d-M) (by omega)
    have a : s (d-M)=1 := by
      rcases hd with l|l
      · rw [show d-M=9^k by omega,powSum]
      rw [show d-M=9^(k+1) by rw [Nat.pow_succ];omega,powSum]
    have b := l.2 a
    change -1 ≤ v M at b
    omega
  · intro i hi h
    dsimp only at *
    have l := upper i (by omega)
    let z := (-1-((M:Int)-1-v i)).toNat
    have d' := s_prefix 8 k z (by unfold z; omega)
    rw [show 8*9^k+z=(v i).toNat by unfold z; omega, small 8 (by decide)] at d'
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
    have c := s_le_of_lt_pow (k/2) (-1-v i).toNat (by have := linear (k/2) (by omega);omega)
    rw [hs i hi]
    unfold update
    rw [if_neg (by omega : ¬0 ≤ v i)]
    omega

end Nonary

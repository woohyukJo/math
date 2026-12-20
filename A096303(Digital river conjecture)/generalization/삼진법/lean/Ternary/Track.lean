import Ternary.Early
import Ternary.Checkpoint
namespace Ternary

structure Track (k M : Nat) (v : Nat → Int) : Prop where
  diag : Diag v 0 M
  lower : ∀ i ≤ M, -1-3*(k:Int) ≤ v i
  last : v M ≤ M
  above : ∀ i < M, v i < 0 →
    v (i+1) + s i + F (-1-v i).toNat = 2*(k:Int)-1
  reset : ∀ i < M, (M:Int) ≤ v i → 1 ≤ v (i+1) ∧ v (i+1) ≤ 6*(k:Int)

theorem trackBounds {k K e M d : Nat} (hk : 1094 ≤ k) (hM : M=2*3^k)
    (hK : M-1 ≤ K) (hu : K ≤ M) (he : e ≤ 1)
    (hd : d = 3*3^k ∨ d = 5*3^k)
    (sp : Rev (2*k+2) (3*k)) (y : Nat → Int) (hy : ready k (y 0))
    (hs : ∀ i < M, y (i+1) = update K e (d-1-i) (y i)) :
    Track k M (fun i => (M:Int)-1-y i) := by
  have power := linear k (by omega)
  have cost (i : Nat) (hi : i < M) : s (d-1-i)+s i = 2*k+2 := by
    have b := doubleBlock k i (by omega)
    rcases hd with l|l <;> rw [l] <;> omega
  have cost' (i : Nat) (hi : i < M) : s (d-1-i+e) ≤ 2*k+4 :=
    s_le_of_lt_pow (k+2) _ (by rw [Nat.pow_add]; omega)
  obtain ⟨f,hf⟩ := sp
  unfold ready center at hy
  have lower (i : Nat) (hi : i ≤ M) : -(2*(k:Int)+4) ≤ y i := by
    induction i with
    | zero => exact hy.1
    | succ i ih =>
      have hl := ih (by omega)
      have c := cost i hi
      have b := cost' i hi
      have a := s_le_of_lt_pow k (-1-y i).toNat (by omega)
      rw [hs _ hi]
      unfold update
      split <;> omega
  have upper (i : Nat) (hi : i ≤ M) :
      y i ≤ (M:Int)+3*k ∧ (0<i → y i ≤ ((2*3^k+f ((d-i)%3^k) : Nat) : Int)) := by
    induction i with
    | zero => exact ⟨by omega,by omega⟩
    | succ i ih =>
      have h := ih (by omega)
      have g := hf ((d-(i+1))%3^k)
      suffices y (i+1) ≤ ((2*3^k+f ((d-(i+1))%3^k) : Nat) : Int) from
        ⟨by omega,fun _ => this⟩
      rw [hs _ hi,show d-(i+1)=d-1-i by omega]
      by_cases h0 : i=0
      · subst i
        have c := cost 0 hi
        rw [s_zero] at c
        have a := s_le_of_lt_pow (k+2) (y 0).toNat (by rw [Nat.pow_add]; omega)
        have b := hf ((d-1-0)%3^k)
        by_cases l : (y 0).toNat < M
        · unfold update
          split <;> omega
        let z := (y 0).toNat-M
        have t := linear (k/4) (by omega)
        have hz : z ≤ 3*k := by unfold z; omega
        have a' := s_le_of_lt_pow (k/4) z (by omega)
        have d' := s_prefix 2 k z (by omega)
        rw [show 2*3^k+z=(y 0).toNat by unfold z; omega, small 2 (by decide)] at d'
        unfold z at d' a'
        unfold update
        split <;> omega
      apply upperStep hk (by omega) hf e _ (by omega)
      rw [show d-1-i+1=d-i by omega]
      exact h.2 (by omega)
  constructor
  · intro i _ hi hl hr
    dsimp only at *
    have b := (doubleBlock k ((M:Int)-1-y i).toNat (by omega)).1
    rw [show 2*3^k-1-((M:Int)-1-y i).toNat=(y i).toNat by omega] at b
    have t := cost i hi
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ y i)]
    omega
  · intro i hi
    have := upper i hi
    omega
  · have t := cost (M-1) (by omega)
    have b := (doubleBlock k 0 (by omega)).1
    rw [s_zero,Nat.sub_zero] at b
    rw [← hM] at b
    have a := cost' (M-1) (by omega)
    have l := lower (M-1) (by omega)
    have c := s_le_of_lt_pow k (-1-y (M-1)).toNat (by omega)
    have u := hs (M-1) (by omega)
    rw [show M-1+1=M by omega] at u
    rw [u]
    unfold update

    split <;> omega
  · intro i hi h
    dsimp only at *
    have l := (upper i (by omega)).1
    let z := (-1-((M:Int)-1-y i)).toNat
    have d' := s_prefix 2 k z (by unfold z; omega)
    rw [show 2*3^k+z=(y i).toNat by unfold z; omega, small 2 (by decide)] at d'
    unfold z at d'
    have c := cost i hi
    rw [hs i hi]
    unfold update F
    rw [if_pos (by omega : 0 ≤ y i)]
    omega
  · intro i hi h
    dsimp only at *
    have l := lower i (by omega)
    have a := cost' i hi
    have b := s_pos (d-1-i+e) (by omega)
    have c := s_le_of_lt_pow (k/4) (-1-y i).toNat (by have := linear (k/4) (by omega); omega)
    rw [hs i hi]
    unfold update
    rw [if_neg (by omega : ¬0 ≤ y i)]
    omega

end Ternary

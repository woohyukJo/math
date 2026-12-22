import Quaternary.Stride.Track
namespace Quaternary.Stride
open Quaternary.Base

def probe (i x : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let z := x+ds x+1
    if z < ds (2*i) then true
    else if 2*(i+1)+1 ≤ z-ds (2*i) then true
    else probe (i+1) (z-ds (2*i)) n

set_option maxRecDepth 2048 in
set_option maxHeartbeats 20000000 in
theorem probes : allN (fun i => allN (fun x =>
    decide (x%3≠(2*i+2-2*(i%2))%3) || probe i x 10) (2*i+1)) 4 = true :=
  by decide +kernel

theorem probe_ok {M : Nat} {v : Nat → Int} (h : Diag v 0 M)
    (size : 1000 < M) (n i : Nat) (l : i+n ≤ 16) (lo : 0 ≤ v i) (hi : v i < 2*(i:Int)+1)
    (t : probe i (v i).toNat n = true) :
    ∃ j ≤ 16, -32 ≤ v j ∧ v j ≤ 80 ∧ (v j < 0 ∨ 2*(j:Int)+1 ≤ v j) := by
  induction n generalizing i with
  | zero => simp [probe] at t
  | succ n ih =>
    have b := h i (by omega) (by omega) lo (by omega)
    have a := s_le_self (2*i)
    have u := s_le_self (v i).toNat
    unfold F rho at b
    rw [probe] at t
    simp only [ds_eq] at t
    by_cases e : v (i+1) < 0 ∨ 2*((i+1:Nat):Int)+1 ≤ v (i+1)
    · exact ⟨i+1,by omega,by omega,by omega,e⟩
    split at t
    · omega
    split at t
    · omega
    rw [show (v i).toNat+s (v i).toNat+1-s (2*i) = (v (i+1)).toNat by omega] at t
    exact ih (i+1) (by omega) (by omega) (by omega) t

def Watch (M : Nat) (v : Nat → Int) := ∃ i, 2*i+1 < M ∧ 2*(i:Int)+1 ≤ v i ∧ 96*v i ≤ 95*(M:Int)

theorem earlyWatch {M k : Nat} {v : Nat → Int} (hk : 250 ≤ k) (hm : M=3*4^k)
    (h : Active k M v) (i : Nat) (hi : i ≤ 3) (hl : 0 ≤ v i) (hu : v i ≤ 12*(k:Int)) :
    Watch M v := by
  have p := lin40 k (by omega)
  by_cases l : 2*(i:Int)+1 ≤ v i
  · exact ⟨i,by omega,l,by omega⟩
  have e := allN_spec (allN_spec probes i (by omega)) (v i).toNat (by omega)
  have ph := h.phase i (by omega) hl
  unfold Fast at ph
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  obtain ⟨j,b,r,u,exit⟩ := probe_ok h.diag (by omega) 10 i (by omega) hl (by omega)
    (e.resolve_left (by omega))
  rcases exit with n|a
  · have t := h.over j (by omega) n
    have := s_le_self (2*j)
    have := s_le_self (-1-v j).toNat
    unfold F rho at t
    exact ⟨j+1,by omega,by omega,by omega⟩
  exact ⟨j,by omega,a,by omega⟩

theorem checkpoint {M k : Nat} {v : Nat → Int} (hk : 250 ≤ k) (hm : M=3*4^k)
    (h : Active k M v) (init : 96*v 0 ≤ 95*(M:Int))
    (lower : -1-7*(k:Int) ≤ v 0) : Watch M v := by
  have p := lin40 k (by omega)
  by_cases a : 0 ≤ v 0
  · by_cases e : 1≤v 0
    · exact ⟨0,by omega,by omega,init⟩
    exact earlyWatch hk hm h 0 (by decide) a (by omega)
  have grow (i : Nat) (hi : i ≤ 3) :
      Watch M v ∨ (v i < 0 ∧ -1-7*(k:Int)+(((3*k-k/2)*i:Nat):Int) ≤ v i) := by
    induction i with
    | zero => exact Or.inr ⟨by omega, by rw [Nat.mul_zero]; omega⟩
    | succ i ih =>
      rcases ih (by omega) with g|⟨n,l⟩
      · exact Or.inl g
      have b := h.over i (by omega) n
      by_cases e : 0 ≤ v (i+1)
      · exact Or.inl (earlyWatch hk hm h (i+1) hi e (by omega))
      have g := s_le_self (2*i)
      have hh := s_le_of_lt_pow (k/8) (-1-v i).toNat (by
        have b1 : 4^(k/8-3) * 64 = 4^(k/8) := by
          rw [show 64=4^3 by rfl,← Nat.pow_add,show k/8-3+3=k/8 by omega]
        have := lin40 (k/8-3) (by omega)
        omega)
      unfold F rho at b
      rw [Nat.mul_succ]
      exact Or.inr ⟨by omega,by omega⟩
  have t := grow 3 (by decide)
  exact t.resolve_right (by omega)

end Quaternary.Stride

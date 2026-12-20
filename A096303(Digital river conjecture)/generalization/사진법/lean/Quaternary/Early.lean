import Quaternary.Track
namespace Quaternary
open Base

def probe (i x : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let z := x+ds x+1
    if z < ds i then true
    else if i < z-ds i then true
    else probe (i+1) (z-ds i) n

set_option maxRecDepth 2048 in
set_option maxHeartbeats 20000000 in
theorem probes : allN (fun j => allN (fun x => probe (j+1) x 90) (j+1)) 16 = true :=
  by decide +kernel

theorem probe_ok {M : Nat} {v : Nat → Int} (h : Diag v 0 M)
    (size : 1000 < M) (n i : Nat) (l : i+n ≤ 110) (lo : 0 ≤ v i) (hi : v i < i)
    (t : probe i (v i).toNat n = true) :
    ∃ j ≤ 110, -110 ≤ v j ∧ v j ≤ 230 ∧ (v j < 0 ∨ (j:Int) ≤ v j) := by
  induction n generalizing i with
  | zero => simp [probe] at t
  | succ n ih =>
    have b := h i (by omega) (by omega) lo (by omega)
    have a := s_le_self i
    have u := s_le_self (v i).toNat
    unfold F at b
    rw [probe] at t
    simp only [ds_eq] at t
    by_cases e : v (i+1) < 0 ∨ ((i+1:Nat):Int) ≤ v (i+1)
    · exact ⟨i+1,by omega,by omega,by omega,e⟩
    split at t
    · omega
    split at t
    · omega
    rw [show (v i).toNat+s (v i).toNat+1-s i = (v (i+1)).toNat by omega] at t
    exact ih (i+1) (by omega) (by omega) (by omega) t

def Watch (M : Nat) (v : Nat → Int) := ∃ i ≤ M, (i:Int) ≤ v i ∧ 24*v i ≤ 23*(M:Int)

theorem earlyWatch {M k : Nat} {v : Nat → Int} (hk : 250 ≤ k) (hm : M=3*4^k)
    (h : Track k M v) (i : Nat) (hi : i ≤ 16) (hl : 0 ≤ v i) (hu : v i ≤ 12*(k:Int)) :
    Watch M v := by
  have p := linear k (by omega)
  by_cases l : (i:Int) ≤ v i
  · exact ⟨i,by omega,l,by omega⟩
  have e := allN_spec probes (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  obtain ⟨j,b,r,u,exit⟩ := probe_ok h.diag (by omega) 90 i (by omega) hl (by omega)
    (allN_spec e _ (by omega))
  rcases exit with n|a
  · have t := h.above j (by omega) n
    have := s_le_self j
    have := s_le_self (-1-v j).toNat
    unfold F at t
    exact ⟨j+1,by omega,by omega,by omega⟩
  exact ⟨j,by omega,a,by omega⟩

theorem checkpoint {M k : Nat} {v : Nat → Int} (hk : 250 ≤ k) (hm : M=3*4^k)
    (h : Track k M v) (init : v 0 = M ∨ 24*v 0 ≤ 23*(M:Int))
    (lower : -1-37*(k:Int) ≤ v 0) : Watch M v := by
  have p := linear k (by omega)
  by_cases l : v 0 = M
  · obtain ⟨a,b⟩ := h.reset 0 (by omega) (by omega)
    exact earlyWatch hk hm h (0+1) (by decide) (by omega) b
  by_cases a : 0 ≤ v 0
  · exact ⟨0,by omega,by omega,by omega⟩
  have grow (i : Nat) (hi : i ≤ 16) :
      Watch M v ∨ (v i < 0 ∧ -1-37*(k:Int)+(((3*k-k/2)*i:Nat):Int) ≤ v i) := by
    induction i with
    | zero => exact Or.inr ⟨by omega, by rw [Nat.mul_zero]; omega⟩
    | succ i ih =>
      rcases ih (by omega) with g|⟨n,l⟩
      · exact Or.inl g
      have b := h.above i (by omega) n
      by_cases e : 0 ≤ v (i+1)
      · exact Or.inl (earlyWatch hk hm h (i+1) hi e (by omega))
      have g := s_le_self i
      have hh := s_le_of_lt_pow (k/8) (-1-v i).toNat (by
        have b1 : 4^(k/8-3) * 64 = 4^(k/8) := by
          rw [show 64=4^3 by rfl,← Nat.pow_add,show k/8-3+3=k/8 by omega]
        have := lin40 (k/8-3) (by omega)
        omega)
      unfold F at b
      rw [Nat.mul_succ]
      exact Or.inr ⟨by omega,by omega⟩
  have t := grow 16 (by decide)
  exact t.resolve_right (by omega)

end Quaternary

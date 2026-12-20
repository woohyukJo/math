import Ternary.Forward
namespace Ternary

def Late (H U a : Nat) := ∃ f : Nat → Nat, ∀ i, a ≤ i →
    H ≤ f i ∧ f i ≤ U ∧ ∀ x ≤ f i, F x+1 ≤ f (i+1)+s i

theorem lateCycle {H U p : Nat} (h : Cycle H U (3^p)) : Late H U (3^p) := by
  obtain ⟨f,e,hf⟩ := h
  refine ⟨fun i => f (i%3^p),?_⟩
  intro i hi
  have m := Nat.mod_lt i (Nat.pow_pos (by decide : 0<3) (n := p))
  have b := hf _ m
  refine ⟨b.1,b.2.1,?_⟩
  intro x hx
  have t := b.2.2 x hx
  have s1 := cost_mod hi
  dsimp only
  by_cases last : i%3^p+1=3^p
  · rw [last] at t
    have := (hf ((i+1)%3^p) (Nat.mod_lt _ (Nat.pow_pos (by decide)))).1
    omega
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%3^p+1<3^p)]
  omega

theorem latePower (p : Nat) (hp : 4 ≤ p) : Late (3^p) (3^(3*p)) (3^(6*p+2)) :=
  lateCycle (closeCycle (forward p hp) (by omega))

open Base
def packed (mask i : Nat) := (mask >>> (9*i))%512

def packedStep (m a H Q c i : Nat) : Bool :=
  decide (H ≤ packed m i) && decide (packed m i ≤ Q) &&
    allN (fun d => let x := packed m i - d
                   decide (x + ds x + c ≤ packed m (i+1)+ds (a+i))) 13

theorem packedOk {m a H Q c n : Nat} (q : Q ≤ 728)
    (ok : allN (packedStep m a H Q c) n = true) (i : Nat) (hi : i<n) :
    H ≤ packed m i ∧ packed m i ≤ Q ∧
      ∀ x ≤ packed m i, F x + c ≤ packed m (i+1)+s (a+i) := by
  have h := allN_spec ok i hi
  simp only [packedStep,Bool.and_eq_true,decide_eq_true_eq,ds_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro x hx
  unfold F
  by_cases hl : packed m i-x < 13
  · have t := of_decide_eq_true (allN_spec h.2 _ hl)
    rwa [show packed m i-(packed m i-x) = x by omega] at t
  have t := of_decide_eq_true (allN_spec h.2 0 (by decide))
  have := s_le_of_lt_pow 6 x (by change x < 729; omega)
  omega

end Ternary

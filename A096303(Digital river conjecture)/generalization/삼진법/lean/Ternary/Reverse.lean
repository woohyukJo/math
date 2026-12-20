import Ternary.Kernel
namespace Ternary
open Base

def Rev (H U : Nat) := ∃ f : Nat → Nat, ∀ i,
  H ≤ f i ∧ f i ≤ U ∧ ∀ x ≤ f (i+1), F x+1 ≤ f i+s i

def val (mask n j : Nat) :=
  (mask >>> (12*(if j < n then j else n+j%n)))%4096

def passes (mask H U n j : Nat) :=
  decide (H ≤ val mask n j) && decide (val mask n j ≤ U) &&
    allN (fun d => let x := val mask n (j+1) - d
                   decide (x+ds x+1 ≤ val mask n j+ds j)) 17

theorem val_mod {n i m : Nat} (hi : n ≤ i) : val m n i = val m n (n+i%n) := by
  unfold val
  rw [if_neg (by omega : ¬i<n),if_neg (by omega : ¬n+i%n<n)]
  simp

theorem val_succ {n i m : Nat} (hi : n ≤ i) :
    val m n (i+1) = val m n (n+i%n+1) := by
  unfold val
  rw [if_neg (by omega : ¬i+1<n),if_neg (by omega : ¬n+i%n+1<n)]
  rw [Nat.add_assoc n, Nat.add_mod_left, Nat.mod_add_mod]

theorem cost_mod {i p : Nat} (hi : 3^p ≤ i) : 1+s (i%3^p) ≤ s i := by
  have a := s_prefix (i/3^p) p (i%3^p) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm, Nat.div_add_mod] at a
  have b := s_pos (i/3^p) ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa using hi))
  omega

theorem certified (mask H U p : Nat) (hu : U ≤ 6560)
    (h : allN (passes mask H U (3^p)) (2*3^p) = true) : Rev H U := by
  let n := 3^p
  let v := val mask n
  have hn : 0 < n := Nat.pow_pos (by decide)
  have g (i : Nat) : H ≤ v i ∧ v i ≤ U ∧ ∀ d < 17,
      v (i+1)-d+s (v (i+1)-d)+1 ≤ v i+s i := by
    let j := if i < n then i else n+i%n
    have r : j < 2*n := by have := Nat.mod_lt i hn; unfold j; split <;> omega
    have a := allN_spec h j r
    simp only [passes, Bool.and_eq_true,decide_eq_true_eq,ds_eq] at a
    have eq : v i = v j ∧ v (i+1) = v (j+1) ∧ s j ≤ s i := by
      unfold j
      split
      · exact ⟨rfl,rfl,Nat.le_refl _⟩
      next hi =>
        have b := cost_mod (p := p) (i := i) (by unfold n at hi; omega)
        have c := s_prefix 1 p (i%n) (Nat.mod_lt _ hn)
        rw [Nat.one_mul,small 1 (by decide)] at c
        exact ⟨val_mod (by omega), val_succ (by omega), by unfold n; unfold n at c; omega⟩
    rw [eq.1,eq.2.1]
    refine ⟨a.1.1,a.1.2,fun d hd => ?_⟩
    exact Nat.le_trans (of_decide_eq_true (allN_spec a.2 d hd)) (Nat.add_le_add_left eq.2.2 _)
  refine ⟨v,fun i => ⟨(g i).1,(g i).2.1,fun x hx => ?_⟩⟩
  have b := (g (i+1)).2.1
  have a := (g i).2.2 0 (by decide)
  unfold F
  by_cases he : v (i+1)-x < 17
  · have t := (g i).2.2 _ he
    rwa [show v (i+1)-(v (i+1)-x) = x by omega] at t
  have := s_le_of_lt_pow 8 x (by change x < 6561; omega)
  omega

end Ternary

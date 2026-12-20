import Quaternary.Forward
import Quaternary.Special
namespace Quaternary

theorem powStrict {a b : Nat} (h : a < b) : 4^a < 4^b := by
  have hle : 4^(a+1) ≤ 4^b := powMono h
  rw [Nat.pow_succ] at hle
  have := grows a
  omega

theorem linear800 (m : Nat) (hm : 7 ≤ m) : 800*m+400 ≤ 4^m := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

/-- A single forward comparison large enough for both negative coordinates. -/
theorem window (k : Nat) (hk : 750 ≤ k) :
    ∃ H U, Fwd H U ∧ 8*k+8+ (48*k)^3 ≤ H ∧ H ≤ U ∧
    U+1 ≤ W (3*k-1) ∧ U+1 < 4^k ∧ U+1 ≤ W (3*k) := by
  obtain ⟨m,b,c⟩ := exponent k (by omega)
  let p := 3*m+13
  have hp : 3*p+1 ≤ (2*(3*k-1))/27 := by
    unfold p
    by_cases l : m ≤ 6
    · omega
    have := linear800 m (by omega)
    omega
  have e : 4^(3*p) < W (3*k-1) := powStrict hp
  have d : W (3*k-1) ≤ W (3*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have t : W (3*k) < 4^k := powStrict (by omega)
  have a : 48*k ≤ 4^(m+4) := by rw [Nat.pow_succ] at c; rw [Nat.pow_add]; omega
  have r := Nat.pow_le_pow_left a 3
  rw [← Nat.pow_mul] at r
  have l : 4^(m+4) ≤ 4^((m+4)*3) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_,_,forward p (by unfold p; omega),?_,
    Nat.pow_le_pow_right (by decide) (by omega),by omega,by omega,by omega⟩
  rw [show p=(m+4)*3+1 by unfold p; omega,Nat.pow_succ 4 ((m+4)*3)]
  omega

/-- Propagate two signed barriers through an arbitrary clock segment. -/
theorem barriers (K e a n : Nat) (lo hi : Nat → Int) (z : Int)
    (hlo : lo (a+n) ≤ z) (hhi : z ≤ hi (a+n))
    (step : ∀ t, a ≤ t → t < a+n → ∀ y, lo (t+1) ≤ y → y ≤ hi (t+1) →
      lo t ≤ update K e t y ∧ update K e t y ≤ hi t) :
    lo a ≤ run K e a n z ∧ run K e a n z ≤ hi a := by
  induction n generalizing z with
  | zero => exact ⟨hlo,hhi⟩
  | succ n ih =>
    have b := step (a+n) (by omega) (by omega) z hlo hhi
    rw [run]
    exact ih _ b.1 b.2 (fun t l r => step t l (by omega))

end Quaternary

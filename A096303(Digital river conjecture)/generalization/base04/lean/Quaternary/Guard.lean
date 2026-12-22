import Quaternary.Special
import Quaternary.Small
import Quaternary.Forward
namespace Quaternary

theorem sparse (k a : Nat) (ha : 4^a ≤ k) (hb : k < 4^(a+1)) :
    ∃ d, 3*k ≤ d*4^a ∧ d*4^a ≤ 6*k ∧ d ≤ 16 ∧ s d ≤ 2 := by
  rw [Nat.pow_succ] at hb
  by_cases b : 3*k ≤ 4*4^a
  · exact ⟨4,b,by omega,by decide,by have := powSum 1; change s 4=1 at this;omega⟩
  by_cases c : 3*k ≤ 8*4^a
  · refine ⟨8,c,by omega,by decide,?_⟩
    change s (4*2) ≤ 2
    rw [s_mul_four,small 2 (by decide)]; decide
  exact ⟨16,by omega,by omega,by decide,by have := powSum 2; change s 16=1 at this;omega⟩

theorem sublinear (a : Nat) (ha : 5 ≤ a) :
    ∃ Q, Comparison 1 (3*(a+2)) Q ∧ Q < 4^a := by
  by_cases sm : a ≤ 19
  · have l := powMono ha
    exact ⟨_,revMono rev1 (by decide) (by omega) (Nat.le_refl _),by omega⟩
  by_cases m : 3*(a+2) ≤ 1024
  · have l := powMono (by omega : 7 ≤ a)
    exact ⟨_,revMono rev2 (by decide) (by omega) (Nat.le_refl _),by omega⟩
  by_cases md : 3*(a+2) ≤ 4^24
  · have l := powMono (by omega : 25 ≤ a)
    exact ⟨_,revMono revMedium (by decide) (by omega) (Nat.le_refl _),by omega⟩
  have e := powMono (by omega : 3*(a+2)/6+1 ≤ a)
  rw [Nat.pow_succ] at e
  have := grows (3*(a+2)/6)
  exact ⟨_,revMono (bigRev _ (by omega : 4^24 ≤ 3*(a+2))) (by decide) (Nat.le_refl _) (Nat.le_refl _),by omega⟩

theorem guards : Guards := by
  intro k hk
  by_cases sm : k ≤ 1023
  · exact smallGuards k hk sm
  obtain ⟨a,ha,hb⟩ := exponent k (by omega)
  have low : 5 ≤ a := by
    by_cases t : a+1 ≤ 5
    · have := powMono t
      omega
    omega
  obtain ⟨Q,⟨f,hf⟩,hq⟩ := sublinear a low
  obtain ⟨d,lo,hi,hd,ds⟩ := sparse k a ha hb
  have w := linear k (by omega)
  have size := lin40 a (by omega)
  have pw : 7*k < 4^(a+3) := by
    rw [Nat.pow_add]
    rw [Nat.pow_succ] at hb
    omega
  refine ⟨fun j => d*4^a + f j + 1, ?_, ?_, ?_, ?_⟩
  · intro j _
    have := (hf j).2.1
    omega
  · intro j _
    omega
  · intro j _ x hx
    have b := hf j
    have c := (hf (j+1)).2.1
    unfold F
    by_cases h : x < d*4^a
    · have p := Nat.mul_le_mul_right (4^a) hd
      have := s_le_of_lt_pow (a+2) x (by rw [Nat.pow_add]; omega)
      omega
    let z := x-d*4^a
    have hz : z ≤ f (j+1) := by unfold z; omega
    have e := s_prefix d a z (by omega)
    rw [show d*4^a+z=x by unfold z; omega] at e
    have t := b.2.2 z hz
    unfold F z at t
    unfold z at e
    omega
  · intro x hx h
    dsimp only
    have b := (hf 0).2.1
    have e := s_le_of_lt_pow (a+3) x (by omega)
    have t := s_le_of_lt_pow (a+3) (F x - 3*k) (by unfold F; omega)
    have z := s_le_of_lt_pow (a+3) (F (F x-3*k)+1-3*k) (by unfold F at *; omega)
    unfold F at *
    omega

theorem returnTheorem {m d : Nat} (hd : d ≤ 3)
    {v : Nat → Nat} (t : Nat) (hs : Follows v t) (ht : t ≤ v t) (hb : t ≤ d*4^m) :
    ∃ i, t ≤ i ∧ i ≤ d*4^m ∧ d*4^m ≤ v i ∧ Safe v t i :=
  diagonalReturn guards hd hs t (by omega) ht hb
end Quaternary

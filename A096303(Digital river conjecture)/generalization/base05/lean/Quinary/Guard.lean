import Quinary.Special
import Quinary.Small
import Quinary.Forward
namespace Quinary

theorem sparse (k a : Nat) (ha : 5^a ≤ k) (hb : k < 5^(a+1)) :
    ∃ d, 4*k ≤ d*5^a ∧ d*5^a ≤ 7*k ∧ d ≤ 25 ∧ s d ≤ 3 := by
  rw [Nat.pow_succ] at hb
  by_cases b : 4*k ≤ 5*5^a
  · exact ⟨5,b,by omega,by decide,by have := powSum 1; change s 5=1 at this;omega⟩
  by_cases c : 4*k ≤ 7*5^a
  · refine ⟨7,c,by omega,by decide,?_⟩
    change s (5*1+2) ≤ 3
    rw [s_digit 1 2 (by decide),small 1 (by decide)]; decide
  by_cases d : 4*k ≤ 10*5^a
  · refine ⟨10,d,by omega,by decide,?_⟩
    change s (5*2) ≤ 3
    rw [s_mul_five,small 2 (by decide)]; decide
  by_cases e : 4*k ≤ 15*5^a
  · refine ⟨15,e,by omega,by decide,?_⟩
    change s (5*3) ≤ 3
    rw [s_mul_five,small 3 (by decide)]; decide
  exact ⟨25,by omega,by omega,by decide,by have := powSum 2; change s 25=1 at this;omega⟩

theorem sublinear (a : Nat) (ha : 4 ≤ a) :
    ∃ Q, Comparison 2 (4*(a+2)) Q ∧ Q < 5^a := by
  by_cases sm : a ≤ 5
  · have l := powMono ha
    exact ⟨_,revMono rev28 (by decide) (by omega) (Nat.le_refl _),by omega⟩
  by_cases m : 4*(a+2) ≤ 3125
  · have l := powMono (by omega : 6 ≤ a)
    exact ⟨_,revMono rev2 (by decide) (by omega) (Nat.le_refl _),by omega⟩
  by_cases md : 4*(a+2) ≤ 5^7
  · have l := powMono (by omega : 8 ≤ a)
    exact ⟨_,revMono revMedium (by decide) (by omega) (Nat.le_refl _),by omega⟩
  have e := powMono (by omega : 4*(a+2)/6+1 ≤ a)
  rw [Nat.pow_succ] at e
  have := grows (4*(a+2)/6)
  exact ⟨_,bigRev _ (by omega),by omega⟩

theorem guards : Guards := by
  intro k hk
  by_cases sm : k ≤ 624
  · exact smallGuards k hk sm
  obtain ⟨a,ha,hb⟩ := exponent k (by omega)
  have low : 4 ≤ a := by
    by_cases t : a+1 ≤ 4
    · have := powMono t
      omega
    omega
  obtain ⟨Q,⟨f,hf⟩,hq⟩ := sublinear a low
  obtain ⟨d,lo,hi,hd,ds⟩ := sparse k a ha hb
  have w := linear k (by omega)
  have size := lin40 a low
  have pw : 8*k < 5^(a+3) := by
    rw [Nat.pow_add]
    rw [Nat.pow_succ] at hb
    omega
  refine ⟨fun j => d*5^a + f j + 1, ?_, ?_, ?_, ?_⟩
  · intro j _
    have := (hf j).2.1
    omega
  · intro j _
    omega
  · intro j _ x hx
    have b := hf j
    have c := (hf (j+1)).2.1
    unfold F
    by_cases h : x < d*5^a
    · have p := Nat.mul_le_mul_right (5^a) hd
      have := s_le_of_lt_pow (a+2) x (by rw [Nat.pow_add]; omega)
      omega
    let z := x-d*5^a
    have hz : z ≤ f (j+1) := by unfold z; omega
    have e := s_prefix d a z (by omega)
    rw [show d*5^a+z=x by unfold z; omega] at e
    have t := b.2.2 z hz
    unfold F z at t
    unfold z at e
    omega
  · intro x hx h
    dsimp only
    have b := (hf 0).2.1
    have e := s_le_of_lt_pow (a+3) x (by omega)
    have t := s_le_of_lt_pow (a+3) (F x - 4*k) (by unfold F; omega)
    have z := s_le_of_lt_pow (a+3) (F (F x-4*k)+1-4*k) (by unfold F at *; omega)
    unfold F at *
    omega

theorem returnTheorem {m d : Nat} (hd : d ≤ 4)
    {v : Nat → Nat} (t : Nat) (hs : Follows v t) (ht : t ≤ v t) (hb : t ≤ d*5^m) :
    ∃ i, t ≤ i ∧ i ≤ d*5^m ∧ d*5^m ≤ v i ∧ Safe v t i :=
  diagonalReturn guards hd hs t (by omega) ht hb
end Quinary

import Nonary.Large
import Nonary.Small
namespace Nonary

theorem sparse (k a : Nat) (ha : 9^a ≤ k) (hb : k < 9^(a+1)) :
    ∃ d, 8*k ≤ d*9^(a+1) ∧ d*9^(a+1) ≤ 24*k ∧ d ≤ 9 ∧ s d ≤ 3 := by
  by_cases b : 8*k ≤ 9^(a+1)
  · rw [Nat.pow_succ] at *
    exact ⟨1,by omega,by omega,by decide,by rw [small 1 (by decide)];decide⟩
  by_cases c : 8*k ≤ 2*9^(a+1)
  · exact ⟨2,c,by omega,by decide,by rw [small 2 (by decide)];decide⟩
  by_cases d : 8*k ≤ 3*9^(a+1)
  · exact ⟨3,d,by omega,by decide,by rw [small 3 (by decide)];decide⟩
  exact ⟨9,by omega,by omega,by decide,by have := powSum 1; change s 9=1 at this;omega⟩

theorem sublinear (a k : Nat) (ha : 3 ≤ a) (hk : 9^a ≤ k) :
    ∃ Q, Comparison 2 (8*(a+2)) Q ∧ Q < 9^(a+1) ∧ Q < 3*k := by
  by_cases sm : a ≤ 9
  · have l := powMono ha
    exact ⟨_,revMono rev88 (by decide) (by omega) (Nat.le_refl _),by rw [Nat.pow_succ];omega,by omega⟩
  by_cases m : 8*(a+2) ≤ 6561
  · have l := powMono (by omega : 5 ≤ a)
    exact ⟨_,revMono rev2 (by decide) (by omega) (Nat.le_refl _),by rw [Nat.pow_succ];omega,by omega⟩
  by_cases md : 8*(a+2) ≤ 9^13
  · have l := powMono (by omega : 14 ≤ a)
    exact ⟨_,revMono revMedium (by decide) (by omega) (Nat.le_refl _),by rw [Nat.pow_succ];omega,by omega⟩
  have e := powMono (by omega : 8*(a+2)/12+1 ≤ a)
  rw [Nat.pow_succ] at e
  have := grows (8*(a+2)/12)
  exact ⟨_,bigRev _ (by omega),by rw [Nat.pow_succ];omega,by omega⟩

theorem guards : Guards := by
  intro k hk
  by_cases sm : k ≤ 728
  · exact smallGuards k hk sm
  obtain ⟨a,ha,hb⟩ := exponent k (by omega)
  have low : 3 ≤ a := by
    by_cases t : a+1 ≤ 3
    · have := powMono t
      omega
    omega
  obtain ⟨Q,⟨f,hf⟩,hq,hu⟩ := sublinear a k low ha
  obtain ⟨d,lo,hi,hd,ds⟩ := sparse k a ha hb
  have w := linear k (by omega)
  rw [Nat.pow_succ] at hb
  have pw : 27*k < 9^(a+3) := by
    rw [Nat.pow_add]

    omega
  refine ⟨fun j => d*9^(a+1) + f j + 1, ?_, ?_, ?_, ?_⟩
  · intro j _
    have := (hf j).2.1
    omega
  · intro j _
    omega
  · intro j _ x hx
    have b := hf j
    have c := (hf (j+1)).2.1
    unfold F
    by_cases h : x < d*9^(a+1)
    · have p := Nat.mul_le_mul_right (9^(a+1)) hd
      have := s_le_of_lt_pow (a+2) x (by rw [show a+2=a+1+1 by omega,Nat.pow_succ 9 (a+1)]; omega)
      omega
    let z := x-d*9^(a+1)
    have hz : z ≤ f (j+1) := by unfold z; omega
    have e := s_prefix d (a+1) z (by omega)
    rw [show d*9^(a+1)+z=x by unfold z; omega] at e
    have t := b.2.2 z hz
    unfold F z at t
    unfold z at e
    omega
  · let g := fun j => 27*k-j*(5*k)
    refine ⟨g,?_,?_,?_⟩
    · have b := (hf 0).2.1
      unfold g;rw [Nat.zero_mul];omega
    · unfold g; omega
    intro j hj
    refine ⟨by unfold g;omega,?_⟩
    intro x hx
    unfold g at *
    rw [Nat.succ_mul j]
    have d := s_le_of_lt_pow (a+3) x (by omega)
    have q : 8*(a+3)+6 ≤ 3*k := by
      by_cases l : a≤6
      · omega
      have := linear a (by omega)
      omega
    unfold F
    omega

end Nonary

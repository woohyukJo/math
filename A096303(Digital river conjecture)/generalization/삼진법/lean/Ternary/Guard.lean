import Ternary.Pivot
import Ternary.Small
import Ternary.Return
namespace Ternary

theorem sublinear (k a : Nat) (hk : 424 ≤ k) (ha : 3^a ≤ k) (hb : k < 3^(a+1)) :
    ∃ Q, Rev (2*(a+3)) Q ∧ Q < 3^a ∧ Q+4*a+16 ≤ k := by
  by_cases sm : a ≤ 9
  · have b : 5 ≤ a := by
      by_cases h : a+1 ≤ 5
      · have r : 3^(a+1) ≤ 3^5 := Nat.pow_le_pow_right (by decide) h
        omega
      omega
    have t : 3^5 ≤ 3^a := Nat.pow_le_pow_right (by decide) b
    exact ⟨115,revMono rev24 (by omega) (by omega),by omega,by omega⟩
  by_cases md : 2*(a+3) ≤ 512
  · have b : 3^10 ≤ 3^a := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨1395,revMono rev512 md (by omega),by omega,by omega⟩
  have r : 3^(2*(a+3)/4+1) ≤ 3^a := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at r
  have := linear a (by omega)
  exact ⟨_,bigRev (2*(a+3)) (by omega),by omega,by omega⟩

theorem sparse (k a : Nat) (ha : 3^a ≤ k) (hb : k < 3^(a+1)) :
    ∃ d, 2*k ≤ d*3^a ∧ d*3^a ≤ 3*k ∧ s d ≤ 2 := by
  rw [Nat.pow_succ] at hb
  by_cases b : 2*k ≤ 3*3^a
  · exact ⟨3,b,by omega,by rw [← show 3*1=3 by rfl,s_mul_three,small 1 (by decide)]; decide⟩
  by_cases c : k ≤ 2*3^a
  · refine ⟨4,by omega,by omega,?_⟩
    change s (3*1+1) ≤ 2
    rw [s_mul_three_add_one,small 1 (by decide)]; decide
  refine ⟨6,by omega,by omega,?_⟩
  change s (3*2) ≤ 2
  rw [s_mul_three,small 2 (by decide)]; decide

theorem guards : Guards := by
  intro k hk
  by_cases sm : k ≤ 423
  · exact smallGuards k hk sm
  obtain ⟨a,ha,hb⟩ := exponent k (by omega)
  obtain ⟨Q,⟨f,hf⟩,hq,ht⟩ := sublinear k a (by omega) ha hb
  obtain ⟨d,lo,hi,hd⟩ := sparse k a ha hb
  have w := linear k (by omega)
  have pow : 4*k < 3^(a+3) := by
    rw [Nat.pow_add]
    rw [Nat.pow_succ] at hb
    omega
  refine ⟨fun j => d*3^a + f j + 1, ?_, ?_, ?_, ?_⟩
  · intro j _
    have := (hf j).2.1
    omega
  · intro j _
    omega
  · intro j _ x hx
    have b := hf j
    have c := (hf (j+1)).2.1
    unfold F
    by_cases h : x < d*3^a
    · have := s_le_of_lt_pow (a+3) x (by omega)
      omega
    let z := x-d*3^a
    have hz : z ≤ f (j+1) := by unfold z; omega
    have e := s_prefix d a z (by omega)
    rw [show d*3^a+z=x by unfold z; omega] at e
    have t := b.2.2 z hz
    unfold F z at t
    unfold z at e
    omega
  · intro x hx h
    have b := (hf 0).2.1
    have e := s_le_of_lt_pow (a+3) x (by omega)
    have t := s_le_of_lt_pow (a+3) (F x - 2*k) (by unfold F; omega)
    unfold F at *
    omega

theorem returnTheorem {m d : Nat} (hd : d ≤ 2)
    {v : Nat → Nat} (t : Nat) (hs : Follows v t) (ht : t ≤ v t) (hb : t ≤ d*3^m) :
    ∃ i, t ≤ i ∧ i ≤ d*3^m ∧ d*3^m ≤ v i ∧ Safe v t i :=
  diagonalReturn guards hd hs t (by omega) ht hb

end Ternary

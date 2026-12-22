import Quaternary.Pivot
import Quaternary.Coeff
import Quaternary.Words
namespace Quaternary

theorem rev0 : Comparison 0 1024 1188 := comparison (a := 3) word0_0 word0_1
theorem rev1 : Comparison 1 64 330 := comparison (a := 4) word1_0 word1_1
theorem rev2 : Comparison 2 1024 9210 := comparison (a := 7) word2_0 word2_1

theorem rev3 : Comparison 3 1024 (4^23) :=
  boost (u := 7) (by decide) (by decide) (by decide) (revMono rev2 (by decide) (by decide) (by decide))

theorem rev6 : Comparison 6 1024 (4^247) := by
  have a := boost (v' := 55) (by decide : 3 ≤ 5) (by decide) (by decide) rev3
  have b := boost (v' := 119) (by decide : 4 ≤ 5) (by decide) (by decide) a
  exact boost (by decide : 5 ≤ 5) (by decide) (by decide) b

theorem revMedium : Comparison 2 (4^24) (4^24+4^23) := by
  obtain ⟨f,hf⟩ := rev3
  refine ⟨fun i => 4^24+f i,fun i => ?_⟩
  have a := hf i
  have b := hf (i+1)
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  by_cases h : x < 4^24
  · have := s_le_of_lt_pow 24 x h
    unfold F
    omega
  have c := s_prefix 1 24 (x-4^24) (by omega)
  rw [Nat.one_mul,show 4^24+(x-4^24)=x by omega,small 1 (by decide)] at c
  have t := a.2.2 (x-4^24) (by omega)
  unfold F at *
  omega
end Quaternary

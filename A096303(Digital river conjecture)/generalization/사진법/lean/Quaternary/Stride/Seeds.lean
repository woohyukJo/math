import Quaternary.Stride.Pivot
import Quaternary.Stride.Coeff
import Quaternary.Stride.Words
namespace Quaternary.Stride

theorem rev0 : Comparison 0 768 1121 := comparison (a := 5) (by decide) word0_0 word0_1
theorem rev1 : Comparison 1 768 1538 := comparison (a := 5) (by decide) word1_0 word1_1
theorem rev2 : Comparison 2 768 6199 := comparison (a := 8) (by decide) word2_0 word2_1

theorem rev64 : Comparison 1 64 220 :=
  comparison (a:=4) (by decide)
    (fromCalc 1 64 220 0 128 220 98 (by decide +kernel) (by decide) (by decide)).1
    (fromCalc 1 64 220 128 128 98 98 (by decide +kernel) (by decide) (by decide)).1

theorem rev3 : Comparison 3 768 (4^22) :=
  boost (u := 7) (by decide) (by decide) (by decide) (by decide) (revMono rev2 (by decide) (by decide) (by decide))

theorem rev6 : Comparison 6 768 (4^233) := by
  have a := boost (v' := 52) (by decide : 3 ≤ 5) (by decide) (by decide) (by decide) rev3
  have b := boost (v' := 112) (by decide : 4 ≤ 5) (by decide) (by decide) (by decide) a
  exact boost (by decide : 5 ≤ 5) (by decide) (by decide) (by decide) b

theorem revMedium : Comparison 2 (4^24) (4^24+4^22) := by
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
end Quaternary.Stride

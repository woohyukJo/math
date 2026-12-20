import Quinary.Pivot
import Quinary.Coeff
import Quinary.Words
namespace Quinary

theorem rev0 : Comparison 0 3125 3266 :=
  comparison (a := 3) word0_0 word0_1

theorem rev2 : Comparison 2 3125 6152 :=
  comparison (a := 5) word2_0 word2_1

theorem rev3 : Comparison 3 3125 31643 :=
  comparison (a := 7) word3_0 word3_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem rev28 : Comparison 2 28 538 :=
  comparison (a := 4)
    (fromCalc 2 28 538 0 625 538 141 (by decide +kernel) (by decide) (by decide)).1
    (fromCalc 2 28 538 625 625 141 141 (by decide +kernel) (by decide) (by decide)).1

theorem revMedium : Comparison 2 (5^7) (5^7+31643) := by
  obtain ⟨f,hf⟩ := rev3
  refine ⟨fun i => 5^7+f i,fun i => ?_⟩
  have a := hf i
  have b := hf (i+1)
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  by_cases h : x < 5^7
  · have := s_le_of_lt_pow 7 x h
    unfold F
    omega
  have c := s_prefix 1 7 (x-5^7) (by omega)
  rw [Nat.one_mul,show 5^7+(x-5^7)=x by omega,small 1 (by decide)] at c
  have t := a.2.2 (x-5^7) (by omega)
  unfold F at *
  omega

theorem rev4 : Comparison 4 3125 (5^23) :=
  boost (u := 7) (by decide) (by decide) (by decide) (revMono rev3 (by decide) (by decide) (by decide))

set_option exponentiation.threshold 503 in
theorem rev8 : Comparison 8 3125 (5^503) := by
  have a := boost (v' := 55) (by decide : 4 ≤ 7) (by decide) (by decide) rev4
  have b := boost (v' := 119) (by decide : 5 ≤ 7) (by decide) (by decide) a
  have c := boost (v' := 247) (by decide : 6 ≤ 7) (by decide) (by decide) b
  exact boost (by decide : 7 ≤ 7) (by decide) (by decide) c
end Quinary

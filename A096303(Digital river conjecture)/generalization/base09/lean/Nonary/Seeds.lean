import Nonary.Coeff
import Nonary.Words
namespace Nonary
theorem rev0 : Comparison 0 6561 6998 := comparison (a := 3) word0_0 word0_1
theorem rev1 : Comparison 1 6561 8581 := comparison (a := 3) word1_0 word1_1
theorem rev2 : Comparison 2 6561 13212 := comparison (a := 4) word2_0 word2_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem rev88 : Comparison 2 88 2020 :=
  comparison (a := 3)
    (fromCalc 2 88 2020 0 729 2020 437 (by decide +kernel) (by decide) (by decide)).1
    (fromCalc 2 88 2020 729 729 437 437 (by decide +kernel) (by decide) (by decide)).1

theorem rev8 : Comparison 8 6561 (9^156) := by
  have t : Comparison 2 6561 (9^5) := revMono rev2 (by decide) (by decide) (by decide)
  have t := boost (v' := 12) (by decide) (by decide : 2 ≤ 8) (by decide) (by decide) t
  have t := boost (v' := 23) (by decide) (by decide : 3 ≤ 8) (by decide) (by decide) t
  have t := boost (v' := 39) (by decide) (by decide : 4 ≤ 8) (by decide) (by decide) t
  have t := boost (v' := 63) (by decide) (by decide : 5 ≤ 8) (by decide) (by decide) t
  have t := boost (v' := 100) (by decide) (by decide : 6 ≤ 8) (by decide) (by decide) t
  have t := boost (v' := 156) (by decide) (by decide : 7 ≤ 8) (by decide) (by decide) t
  exact t

theorem rev9 : Comparison 9 6561 (9^240) :=
  boost (by decide) (by decide) (by decide) (by decide) rev8
end Nonary

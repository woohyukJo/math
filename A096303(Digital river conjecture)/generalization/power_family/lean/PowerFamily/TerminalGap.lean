import PowerFamily.SmallMove
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/- The short sequence of applications to the smallest allowed radix.
    The arithmetic simplifications are verified by kernel reduction. -/
set_option maxHeartbeats 1500000 in
theorem smallGap (rd : D=16) {y : Nat → Int} (h : R.Rising y) : (R.Δ:Int) ≤ y 0 := by
  obtain ⟨rad,Mval,Bval,loss⟩ := R.digits17 rd
  have first := R.levelZero h
  unfold levelAt at first
  rw [Nat.zero_mul,Bval,loss] at first
  have at68 : (-39:Int) ≤ y 19652 := first
  have at55 : (-39:Int) ≤ y 15895 := R.jump17 rd h 0 19652 15895
    (by decide) (by decide) at68
  have at54 : (104:Int) ≤ y 15606 := Int.le_trans (by decide)
    (R.move17 rd h 3 3 0 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at55))
  have at53 : (535:Int) ≤ y 15317 := Int.le_trans (by decide)
    (R.move17 rd h 3 2 0 0 (104) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at54))
  have at52 : (1542:Int) ≤ y 15028 := Int.le_trans (by decide)
    (R.move17 rd h 3 1 0 1 (535) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at53))
  have at51 : (3989:Int) ≤ y 14739 := Int.le_trans (by decide)
    (R.move17 rd h 3 0 0 5 (1542) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at52))
  have at50 : (4420:Int) ≤ y 14450 := Int.le_trans (by decide)
    (R.move17 rd h 2 16 0 13 (3989) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at51))
  have at49 : (4874:Int) ≤ y 14161 := Int.le_trans (by decide)
    (R.move17 rd h 2 15 0 15 (4420) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at50))
  have at40 : (4874:Int) ≤ y 11560 := R.jump17 rd h 1 14161 11560
    (by decide) (by decide) at49
  have at39 : (5017:Int) ≤ y 11271 := Int.le_trans (by decide)
    (R.move17 rd h 2 5 1 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at40))
  have at38 : (5448:Int) ≤ y 10982 := Int.le_trans (by decide)
    (R.move17 rd h 2 4 1 0 (104) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at39))
  have at37 : (6455:Int) ≤ y 10693 := Int.le_trans (by decide)
    (R.move17 rd h 2 3 1 1 (535) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at38))
  have at36 : (8902:Int) ≤ y 10404 := Int.le_trans (by decide)
    (R.move17 rd h 2 2 1 5 (1542) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at37))
  have at35 : (9787:Int) ≤ y 10115 := Int.le_trans (by decide)
    (R.move17 rd h 2 1 1 13 (3989) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at36))
  have at25 : (9787:Int) ≤ y 7225 := R.jump17 rd h 2 10115 7225
    (by decide) (by decide) at35
  have at24 : (9930:Int) ≤ y 6936 := Int.le_trans (by decide)
    (R.move17 rd h 1 7 2 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at25))
  have at23 : (10361:Int) ≤ y 6647 := Int.le_trans (by decide)
    (R.move17 rd h 1 6 2 0 (104) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at24))
  have at22 : (11368:Int) ≤ y 6358 := Int.le_trans (by decide)
    (R.move17 rd h 1 5 2 1 (535) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at23))
  have at21 : (13815:Int) ≤ y 6069 := Int.le_trans (by decide)
    (R.move17 rd h 1 4 2 5 (1542) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at22))
  have at20 : (14700:Int) ≤ y 5780 := Int.le_trans (by decide)
    (R.move17 rd h 1 3 2 13 (3989) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at21))
  have at19 : (16571:Int) ≤ y 5491 := Int.le_trans (by decide)
    (R.move17 rd h 1 2 3 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at20))
  have at18 : (19613:Int) ≤ y 5202 := Int.le_trans (by decide)
    (R.move17 rd h 1 1 3 6 (1832) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at19))
  have at17 : (22348:Int) ≤ y 4913 := Int.le_trans (by decide)
    (R.move17 rd h 1 0 4 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at18))
  have at16 : (23355:Int) ≤ y 4624 := Int.le_trans (by decide)
    (R.move17 rd h 0 16 4 9 (2696) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at17))
  have at15 : (24526:Int) ≤ y 4335 := Int.le_trans (by decide)
    (R.move17 rd h 0 15 4 12 (3703) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at16))
  have at12 : (24526:Int) ≤ y 3468 := R.jump17 rd h 5 4335 3468
    (by decide) (by decide) at15
  have at11 : (24669:Int) ≤ y 3179 := Int.le_trans (by decide)
    (R.move17 rd h 0 11 5 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at12))
  have at10 : (25100:Int) ≤ y 2890 := Int.le_trans (by decide)
    (R.move17 rd h 0 10 5 0 (104) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at11))
  have at9 : (26107:Int) ≤ y 2601 := Int.le_trans (by decide)
    (R.move17 rd h 0 9 5 1 (535) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at10))
  have at8 : (28554:Int) ≤ y 2312 := Int.le_trans (by decide)
    (R.move17 rd h 0 8 5 5 (1542) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at9))
  have at7 : (29439:Int) ≤ y 2023 := Int.le_trans (by decide)
    (R.move17 rd h 0 7 5 13 (3989) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at8))
  have at6 : (31310:Int) ≤ y 1734 := Int.le_trans (by decide)
    (R.move17 rd h 0 6 6 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at7))
  have at5 : (34352:Int) ≤ y 1445 := Int.le_trans (by decide)
    (R.move17 rd h 0 5 6 6 (1832) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at6))
  have at4 : (37087:Int) ≤ y 1156 := Int.le_trans (by decide)
    (R.move17 rd h 0 4 7 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at5))
  have at3 : (39265:Int) ≤ y 867 := Int.le_trans (by decide)
    (R.move17 rd h 0 3 7 6 (2696) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at4))
  have at2 : (42864:Int) ≤ y 578 := Int.le_trans (by decide)
    (R.move17 rd h 0 2 8 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at3))
  have at1 : (44178:Int) ≤ y 289 := Int.le_trans (by decide)
    (R.move17 rd h 0 1 8 6 (3560) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at2))
  have at0 : (48641:Int) ≤ y 0 := Int.le_trans (by decide)
    (R.move17 rd h 0 0 9 0 (-39) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Int.le_trans (by decide +kernel) at1))
  unfold Δ p₀ k₀
  rw [rad,Mval,rd]
  exact Int.le_trans (by decide) at0

theorem terminalGap {y : Nat → Int} (h : R.Rising y) : (R.Δ:Int) ≤ y 0 := by
  by_cases l : 5≤R.a
  · exact R.bigGap h l
  have := R.ha
  exact R.smallGap (by rw [R.power,show R.a=4 by omega]) h

end PowerFamily.Radix

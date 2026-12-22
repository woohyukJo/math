import Classification.Quartic.Certified

namespace Classification.Octal.Quartic
open Grid Envelope
open Cell (total)

private theorem costTiming :
    10004*(total (wt 4) 2*radixSum^6+wt 4 2*den^6) <
      2180*997*span (wt 7) 4 8*radixSum^3 := by
  let f := fun x => price 7 (dig x)
  have eq (n : Nat) (le : n≤8) : total (wt 7) n=total f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (by omega),wt,digEq n (by omega)]
  have g : total (wt 4) 2=price 4 0+price 4 1 := by
    change 0+wt 4 0+wt 4 1=_
    rw [Nat.zero_add,wt,wt,O.s_zero,O.small 1 O.nontriv]
  rw [span,eq 8 (by decide),eq 4 (by decide),g,wt,O.small 2 (by decide)]
  unfold f
  decide +kernel

private theorem clockTiming {k : Nat} (hk : 3≤k) :
    total (wt (7+k)) (2*8^(k+3)+8^(k-3))=
      (total (wt 4) 2*radixSum^6+wt 4 2*den^6)*radixSum^(k-3) := by
  have e := weightWord (k:=k+3) (show 2<8^4 by decide)
    (show 8^(k-3)≤8^(k+3) from O.pow_mono (by omega))
  have start := weightScale (k+3) (by decide : 2≤8^4)
  have tail := shortTotal 6 (k-3)
  rw [show 6+(k-3)=k+3 by omega] at tail
  rw [show 4+(k+3)=7+k by omega] at e start
  have le := Cell.extendTotal (wt (7+k)) (Nat.le_add_right (2*8^(k+3)) (8^(k-3)))
  rw [span,start,tail] at e
  rw [start] at le
  rw [Nat.add_mul,Nat.mul_assoc (total _ _),← Nat.pow_add,
    show 6+(k-3)=k+3 by omega,Nat.mul_assoc (wt 4 2)]
  omega

private theorem strictTiming {k : Nat} (hk : 40≤k) :
    10004*total (wt (7+k)) (2*8^(k+3)+8^(k-3)) <
      goal*span (mass (7+k)) (4*8^k+8^(k-12)) (8*8^k) := by
  have hi := Nat.mul_le_mul_left 2180 (range hk (by decide : 7≤8)
    (by decide : 4<8) (by decide))
  rw [← Nat.mul_assoc 2180 1000,show 2180*1000=goal by decide] at hi
  have t := Nat.mul_lt_mul_of_pos_right costTiming
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k-3))
  rw [Nat.mul_assoc 10004,Nat.mul_assoc (2180*997*span _ _ _),← Nat.pow_add,
    show 3+(k-3)=k by omega, Nat.mul_right_comm (2180*997),Nat.mul_assoc 2180 997,Nat.mul_assoc 2180] at t
  rw [clockTiming (by omega)]
  exact Nat.lt_of_lt_of_le t hi

private theorem directTiming {k : Nat} (data : DataOK) (hk : 40≤k) :
    Delay 2 4 0 (4*8^(k+4)) (8*8^(k+4)) (2*8^(k+3)+8^(k-3)) := by
  intro i j x y time low tag path
  have width : 4096*8^k=8^(k+4) := by
    change 8^4*8^k=_
    rw [← Nat.pow_add,Nat.add_comm 4]
  have gap : 0<8^(k-12) := O.pow_pos _
  have start : x<4096*(4*8^k+8^(k-12)) := by
    rw [Nat.mul_add,Nat.mul_left_comm 4096 4,width];omega
  have spaceLimit : 8*8^k≤8^(7+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by decide)
  have stop : j≤8^(7+k) := by
    have : 8^(k-3)≤8^(k+3) := O.pow_mono (by omega : k-3≤k+3)
    rw [show 7+k=4+(k+3) by omega,Nat.pow_add]
    omega
  by_cases done : 8*8^(k+4)≤y
  · have g := passage data spaceLimit start stop
      (by rw [Nat.mul_left_comm 4096 8,width];exact done) tag path
    have h := Nat.le_trans (spanTotal (wt (7+k)) i j) (Cell.extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ h)) (strictTiming hk))
  omega

/-- A half-height start must pay for spatial prefixes 4 through 7.
    The available clock mass covers two words and a shorter suffix. -/
theorem timing {h : Nat} (hh : 80≤h) :
    Delay 2 4 0 (4*8^(h-1)) (8^h) (2*8^(h-2)+8^(h-8)) := by
  have g : Delay 2 4 0 (4*8^(h-5+4)) (8*8^(h-5+4))
      (2*8^(h-5+3)+8^(h-5-3)) := directTiming certified (by omega : 40≤h-5)
  rw [show h-5+4=h-1 by omega,show h-5+3=h-2 by omega,
    show h-5-3=h-8 by omega,← Nat.pow_succ',show (h-1).succ=h by omega] at g
  exact g

end Classification.Octal.Quartic

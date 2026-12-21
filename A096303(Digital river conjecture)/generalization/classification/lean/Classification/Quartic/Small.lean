import Classification.Quartic.Delay

namespace Classification.Octal.Quartic
open Grid Envelope
open Cell (total)

private theorem costSmall :
    10004*(total (wt 4) 2*radixSum^4+wt 4 2*den^4) <
      2180*997*span (wt 7) 3 7*radixSum := by
  let f := fun x => price 7 (dig x)
  have eq (n : Nat) (le : n≤7) : total (wt 7) n=total f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (by omega),wt,digEq n (by omega)]
  have g : total (wt 4) 2=price 4 0+price 4 1 := by
    change 0+wt 4 0+wt 4 1=_
    rw [Nat.zero_add,wt,wt,O.s_zero,O.small 1 O.nontriv]
  rw [span,eq 7 (by decide),eq 3 (by decide),g,wt,O.small 2 (by decide)]
  unfold f
  decide +kernel

private theorem clockSmall {k : Nat} (hk : 1≤k) :
    total (wt (7+k)) (2*8^(k+3)+8^(k-1))=
      (total (wt 4) 2*radixSum^4+wt 4 2*den^4)*radixSum^(k-1) := by
  have e := weightWord (k:=k+3) (show 2<8^4 by decide)
    (show 8^(k-1)≤8^(k+3) from O.pow_mono (by omega))
  have start := weightScale (k+3) (by decide : 2≤8^4)
  have tail := shortTotal 4 (k-1)
  rw [show 4+(k-1)=k+3 by omega] at tail
  rw [show 4+(k+3)=7+k by omega] at e start
  have le := Cell.extendTotal (wt (7+k)) (Nat.le_add_right (2*8^(k+3)) (8^(k-1)))
  rw [span,start,tail] at e
  rw [start] at le
  rw [Nat.add_mul,Nat.mul_assoc (total _ _),← Nat.pow_add,
    show 4+(k-1)=k+3 by omega,Nat.mul_assoc (wt 4 2)]
  omega

private theorem strictSmall {k : Nat} (hk : 40≤k) :
    10004*total (wt (7+k)) (2*8^(k+3)+8^(k-1)) <
      goal*span (mass (7+k)) (3*8^k+8^(k-12)) (7*8^k) := by
  have hi := Nat.mul_le_mul_left 2180 (range hk (by decide : 7≤8)
    (by decide : 3<7) (by decide))
  rw [← Nat.mul_assoc 2180 1000,show 2180*1000=goal by decide] at hi
  have t := Nat.mul_lt_mul_of_pos_right costSmall
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k-1))
  rw [Nat.mul_assoc 10004,Nat.mul_assoc (2180*997*span _ _ _),← Nat.pow_succ',
    show (k-1).succ=k by omega, Nat.mul_right_comm (2180*997),Nat.mul_assoc 2180 997,Nat.mul_assoc 2180] at t
  rw [clockSmall (by omega)]
  exact Nat.lt_of_lt_of_le t hi

private theorem excessDelay {k : Nat} (data : DataOK) (hk : 40≤k) :
    Delay 2 4 0 (3*8^(k+4)+8^(k-10)) (7*8^(k+4)) (2*8^(k+3)+8^(k-1)) := by
  intro i j x y time low tag path
  have width : 4096*8^k=8^(k+4) := by
    change 8^4*8^k=_
    rw [← Nat.pow_add,Nat.add_comm 4]
  have gap : 8^(k-10)<4096*8^(k-12) := by
    change _<8^4*8^(k-12)
    rw [← Nat.pow_add]
    exact O.powStrict (by omega)
  have start : x<4096*(3*8^k+8^(k-12)) := by
    rw [Nat.mul_add,Nat.mul_left_comm 4096 3,width];omega
  have spaceLimit : 7*8^k≤8^(7+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by decide)
  have stop : j≤8^(7+k) := by
    have : 8^(k-1)≤8^(k+3) := O.pow_mono (by omega : k-1≤k+3)
    rw [show 7+k=4+(k+3) by omega,Nat.pow_add]
    omega
  by_cases done : 7*8^(k+4)≤y
  · have g := passage data spaceLimit start stop
      (by rw [Nat.mul_left_comm 4096 7,width];exact done) tag path
    have h := Nat.le_trans (spanTotal (wt (7+k)) i j) (Cell.extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ h)) (strictSmall hk))
  omega

/-- Remove one unit of position prefix. The excess is a coefficient-four
    path and the remaining seven units have sufficient cell weight. -/
theorem smallDelay {h : Nat} (data : DataOK) (hh : 80≤h) :
    Delay 2 3 0 (4*8^(h-3)+8^(h-17)) (8^(h-2)) (2*8^(h-4)+8^(h-8)) := by
  intro i j x y time low tag path
  have scale : 8^(h-2)=8*8^(h-3) := by
    rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]
  by_cases done : 8^(h-2)≤y
  · have sum : O.s (8^(h-3))=1 := O.powSum _
    have growth : 300*(h-3)+600<8^(h-3) := Reverse.growth O _ (by omega)
    have enter (z : Nat) (small : z<8^(h-3)) :
        z+O.s z+3≤8^(h-3)+(3*8^(h-3)+8^(h-17))+0 := by
      have : O.s z≤7*(h-3) := O.lowDigits _ _ small
      have := Nat.zero_le (8^(h-17))
      omega
    obtain ⟨t,v,sv,ph,p⟩ := excess (c':=4) (d':=0) (by omega) enter
      (by omega) tag path (by omega)
    have rule : Delay 2 4 0 (3*8^(h-3)+8^(h-17)) (7*8^(h-3)) (2*8^(h-4)+8^(h-8)) := by
      have r : Delay 2 4 0 (3*8^(h-7+4)+8^(h-7-10)) (7*8^(h-7+4))
          (2*8^(h-7+3)+8^(h-7-1)) := excessDelay data (by omega : 40≤h-7)
      rw [show h-7+4=h-3 by omega,show h-7-10=h-17 by omega,
        show h-7+3=h-4 by omega,show h-7-1=h-8 by omega] at r
      exact r
    have := rule time sv ph p
    omega
  omega

end Classification.Octal.Quartic

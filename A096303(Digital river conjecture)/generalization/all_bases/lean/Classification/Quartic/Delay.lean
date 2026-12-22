import Classification.Quartic.Passage
import Classification.OctalFourth
namespace Classification.Octal.Quartic
open Grid Envelope
open Cell (total)

theorem priceTest : 10004*den^2*radixSum^4 < 2180*997*span (wt 6) 49 64 := by
  let f := fun x => price 6 (dig x)
  have eq (n : Nat) (le : n≤64) : total (wt 6) n=total f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (by omega),wt,digEq n (by omega)]
  rw [span,eq 64 (by decide),eq 49 (by decide)]
  unfold f
  decide +kernel

theorem strict {k : Nat} (hk : 40≤k) :
    10004*total (wt (6+k)) (8^(k+4)) <
      goal*span (mass (6+k)) (49*8^k+8^(k-12)) (64*8^k) := by
  have hi := Nat.mul_le_mul_left 2180 (range hk (by decide : 6≤8)
    (by decide : 49<64) (by decide))
  rw [← Nat.mul_assoc 2180 1000,show 2180*1000=goal by decide] at hi
  have left := shortTotal 2 (k+4)
  rw [show 2+(k+4)=6+k by omega] at left
  apply Nat.lt_of_lt_of_le _ hi
  have t := Nat.mul_lt_mul_of_pos_right priceTest
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k))
  rw [left,Nat.pow_add]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at t ⊢
  exact t

theorem timed {k : Nat} (data : DataOK) (hk : 40≤k) :
    Delay 2 4 0 (49*8^(k+4)+8^(k+6-17)) (8^(k+6)) (8^(k+4)) := by
  intro i j x y time small tag path
  have width : 4096*8^k=8^(k+4) := by
    change 8^4*8^k=_
    rw [← Nat.pow_add,Nat.add_comm 4]
  have high : 4096*(64*8^k)=8^(k+6) := by
    change 8^4*(8^2*8^k)=_
    rw [← Nat.pow_add,← Nat.pow_add,show 4+(2+k)=k+6 by omega]
  have gap : 8^(k+6-17)<4096*8^(k-12) := by
    change _<8^4*8^(k-12)
    rw [← Nat.pow_add]
    exact O.powStrict (by omega)
  have bound : x<4096*(49*8^k+8^(k-12)) := by
    rw [Nat.mul_add,Nat.mul_left_comm 4096 49,width];omega
  have size : 64*8^k≤8^(6+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by decide)
  have limit : j≤8^(6+k) :=
    Nat.le_trans time (O.pow_mono (by omega : k+4≤6+k))
  by_cases done : 8^(k+6)≤y
  · have g := passage data size bound limit (by rw [high];exact done) tag path
    have h := Nat.le_trans (spanTotal (wt (6+k)) i j) (Cell.extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ h)) (strict hk))
  omega

theorem fourth {h : Nat} (data : DataOK) (hh : 74≤h) : GateBound.FourthDelay h := by
  intro i j x y small tag path time
  have bound : Delay 2 4 0 (49*8^(h-6+4)+8^(h-6+6-17)) (8^(h-6+6)) (8^(h-6+4)) :=
    timed data (by omega : 40≤h-6)
  rw [show h-6+4=h-2 by omega,Nat.sub_add_cancel (by omega : 6≤h)] at bound
  have eq : 8^(h-1)=8*8^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  exact bound time (by omega) tag (fromPath path)

end Classification.Octal.Quartic

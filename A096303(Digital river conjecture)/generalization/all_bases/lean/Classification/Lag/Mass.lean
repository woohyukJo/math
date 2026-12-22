import Classification.Lag.Power

namespace Classification.Octal.Lag
open Cell Grid

/-- In a prefix of at most seventy octal digits, the first cell of a
    512-cell word is the only possible exception to goodness. -/
private theorem innerGood {h p t : Nat} (short : h+3≤70) (hp : p<8^h)
    (lo : p*8^3+1≤t) (hi : t<(p+1)*8^3) : Good t := by
  have low : p*512+1≤t := lo
  have high : t<(p+1)*512 := hi
  have size : t<8^70 := by
    have u := Nat.mul_le_mul_right (8^3) (show p+1≤8^h from hp)
    rw [← Nat.pow_add] at u
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi u) (O.pow_mono short)
  let z := t-p*512
  have small : z<512 := by unfold z;omega
  have split : O.s (p*512+z)=O.s p+O.s z := O.prefixSum _ 3 _ small
  rw [show p*512+z=t by unfold z;omega] at split
  intro x lx
  by_cases early : x<p*8^7
  · have bound : x<8^74 := by
      rw [show 74=4+70 by decide,Nat.pow_add]
      exact Nat.lt_trans lx (Nat.mul_lt_mul_of_pos_left size (show 0<4096 by decide))
    have : O.s x≤518 := O.lowDigits 74 _ bound
    change x<p*2097152 at early
    omega
  let y := x-p*8^7
  have sy : y<8^7 := by
    unfold y
    change x-p*2097152<2097152
    omega
  have dig : O.s (p*8^7+y)=O.s p+O.s y := O.prefixSum _ 7 _ sy
  rw [show p*8^7+y=x by unfold y;omega] at dig
  have : O.s y≤49 := O.lowDigits 7 _ sy
  omega

private theorem oneBlock {h p : Nat} (short : h+3≤70) (hp : p<8^h) :
    989*span (wt (h+3)) (p*8^3) ((p+1)*8^3)≤
      1000*span (mass (h+3)) (p*8^3+1) ((p+1)*8^3) := by
  have keep : span (wt (h+3)) (p*8^3+1) ((p+1)*8^3) ≤
      span (mass (h+3)) (p*8^3+1) ((p+1)*8^3) := by
    apply spanMono
    intro t lo hi
    rw [goodMass (innerGood short hp lo hi)];omega
  have full : span (wt (h+3)) (p*8^3) ((p+1)*8^3)=wt h p*radixSum^3 := by
    rw [Nat.succ_mul,weightWord hp (Nat.le_refl _),whole]
  have first : span (wt (h+3)) (p*8^3) (p*8^3+1)=wt h p*den^3 := by
    rw [weightWord hp (by decide : 1≤8^3),total,total]
    have e : wt 3 0=den^3 := by rw [wt,O.s_zero];decide +kernel
    rw [e,Nat.zero_add]
  have small := Nat.mul_le_mul_left (wt h p) (show 1000*den^3≤11*radixSum^3 by decide +kernel)
  rw [Nat.mul_left_comm _ 1000,Nat.mul_left_comm _ 11] at small
  have j := join (wt (h+3)) (Nat.le_add_right (p*8^3) 1) (show p*8^3+1≤(p+1)*8^3 by omega)
  omega

private theorem manyBlocks {h a b : Nat} (short : h+3≤70) (lt : a<b) (hi : b≤8^h) :
    989*span (wt (h+3)) (a*8^3) (b*8^3)≤
      1000*span (mass (h+3)) (a*8^3+1) (b*8^3) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step := oneBlock short (show b<8^h from hi)
    by_cases last : a=b
    · subst a;exact step
    have t := ih (by omega) (by omega)
    have l : a*8^3+1≤b*8^3 := by omega
    have u : b*8^3≤(b+1)*8^3 := by omega
    rw [join _ (by omega : a*8^3≤b*8^3) u,Nat.mul_add,
      join (mass (h+3)) l u,Nat.mul_add]
    exact Nat.add_le_add t (Nat.le_trans step (Nat.mul_le_mul_left _
      (contained _ (Nat.le_add_right _ _) (Nat.le_refl _))))

theorem trimmed {k X Y : Nat} (lo : 3≤k) (hi : k≤64) (lt : X<Y) (lim : Y≤512) :
    989*span (wt (6+k)) (X*8^k) (Y*8^k) ≤
      1000*span (mass (6+k)) (X*8^k+1) (Y*8^k) := by
  have last : Y*8^(k-3)≤8^(6+(k-3)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega : Y≤8^6)
  have h := manyBlocks (by omega : 6+(k-3)+3≤70)
    (Nat.mul_lt_mul_of_pos_right lt (O.pow_pos (k-3))) last
  change 989*span (wt (6+(k-3)+3)) (X*8^(k-3)*8^3) (Y*8^(k-3)*8^3) ≤
    1000*span (mass (6+(k-3)+3)) (X*8^(k-3)*8^3+1) (Y*8^(k-3)*8^3) at h
  rw [show 6+(k-3)+3=6+k by omega,Nat.mul_assoc X,Nat.mul_assoc Y,
    ← Nat.pow_add,Nat.sub_add_cancel lo] at h
  exact h

end Classification.Octal.Lag

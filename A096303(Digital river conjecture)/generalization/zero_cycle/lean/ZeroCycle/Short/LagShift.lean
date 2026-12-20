import ZeroCycle.Short.Strict
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem prefixPower (k : Nat) :
    b^(k+1) = D*b^k+b^k := by
  rw [Nat.pow_succ,Nat.mul_comm]
  conv => lhs;arg 1;rw [R.base]
  rw [Nat.succ_mul]

theorem subLag {k d : Nat} {y : Nat → Int} (hk : 3 ≤ k) (hd : 1≤d) (hd' : d≤D)
    (h : R.Lag (k+1) y) : R.Lag k (fun i => y (d*b^k+i)-(d*b^k:Nat)) := by
  let P := d*b^k
  have big : R.B ≤ b^k := R.pow_mono hk
  have l := R.squareLarge
  have m := R.Blarge
  have pos := R.low
  have z := R.base
  have a : b^k ≤ P := Nat.le_mul_of_pos_left _ hd
  have e : P+b^k ≤ b^(k+1) := by
    rw [R.prefixPower]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd') _
  have cost (i : Nat) (hi : i<b^k) : R.s (P+i)=d+R.s i := by
    unfold P
    rw [R.prefixSum d k i hi,R.small d (by omega)]
  change R.Lag k (fun i => y (P+i)-P)
  constructor
  · intro i hi
    have := h.below (P+i) (by omega)
    omega
  · intro i hi lo
    have u := h.below (P+i) (by omega)
    have t := h.inside (P+i) (by omega) (by omega)
    let x := (y (P+i)-P).toNat
    have q := cost x (by unfold x;omega)
    rw [show P+x=(y (P+i)).toNat by unfold x;omega] at q
    rw [cost _ hi] at t
    rw [← Nat.add_assoc]
    unfold F x at *
    omega
  · intro i hi lo
    rw [← Nat.add_assoc]
    have t := R.lagUpper h (P+i) (by omega)
    have q := R.digitUnder (d:=d) (k:=k) (x:=(y (P+i)).toNat) (by omega)
      (by change _<P;omega)
    rw [cost _ hi,Nat.mul_succ] at t
    unfold F at t
    omega
  intro i hi lo
  obtain ⟨n,t⟩ := h.aligned (P+i) (by omega) (by omega)
  exact ⟨n,by omega⟩

end ZeroCycle.Short.Radix

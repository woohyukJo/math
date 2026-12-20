import ZeroCycle.Short.LagShift
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Uniform endpoint estimate in translated signed coordinates. -/
theorem lagHigh {k : Nat} (hk : 28≤k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (b^k)+((b^(k-1):Nat):Int) ≤ 2*((b^k:Nat):Int) := by
  induction hk generalizing y with
  | refl =>
    have t := R.lagBase (by decide) (by decide) h
    have e : 2*R.B<b^27 := R.double (by decide : 3<27)
    have := R.double (by decide : 27<28)
    change 2*y (b^28)+((b^27:Nat):Int) ≤ _
    omega
  | @step k hk ih =>
    change 28≤k at hk
    change R.Lag (k+1) y at h
    let N := b^k
    let C := D*N
    let L := D*(k+1)+1
    have eq : b^(k+1)=C+N := R.prefixPower k
    have d := R.low
    have l := R.base
    have cn : N≤C := Nat.le_mul_of_pos_left _ R.dPos
    have np : 0<N := R.pow_pos _
    have gap : b^(k-1) ≤ N := R.pow_mono (by omega)
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := R.capLate k hk
    rw [Nat.mul_assoc] at hj
    change 2*U≤N at hu
    change J<N at hl
    have start : 2*y C+((b^(k-1):Nat):Int) ≤ 2*(C:Int) := by
      have sub := R.subLag (d:=D-1) (by omega) (by omega) (by omega) h
      have t := ih sub
      have q : (D-1)*b^k+b^k=C := by rw [← Nat.succ_mul,show (D-1).succ=D by omega]
      change 2*(y ((D-1)*b^k+b^k)-((D-1)*b^k:Nat))+_ ≤ _ at t
      rw [q] at t
      unfold N at *
      omega
    have early (i : Nat) (hi : i≤J) :
        2*y (C+i)+((b^(k-1):Nat):Int) ≤ 2*(C:Int)+2*((L*i:Nat):Int) := by
      induction i with
      | zero => rw [Nat.add_zero,Nat.mul_zero];omega
      | succ i ih' =>
        have t := R.lagUpper h (C+i) (by omega)
        have u := h.below (C+i) (by omega)
        have q := R.lowDigits (k+1) (y (C+i)).toNat (by omega)
        have w := ih' (by omega)
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at t
        unfold L at *
        omega
    let z := fun i => (y (C+i)-C).toNat
    have late (j : Nat) (hj' : J≤j) (hj'' : j≤N) : f j (z j) := by
      induction hj' with
      | refl =>
        have t := early J (by omega)
        apply (hf J (by omega)).1
        unfold z L at *
        omega
      | @step i hi ih' =>
        change J≤i at hi
        change f (i+1) (z (i+1))
        have t := ih' (by omega)
        have a := hf i hi
        have r := hf (i+1) (by omega)
        have u := a.2.1 _ t
        have m := R.lagUpper h (C+i) (by omega)
        have cost : R.s (C+i)=D+R.s i := by
          unfold C N
          rw [R.prefixSum D k i hj'',R.small D (by omega)]
        by_cases sm : y (C+i)<C
        · have w := h.below (C+i) (by omega)
          have p := R.lowDigits (k+1) (y (C+i)).toNat (by omega)
          apply r.1
          unfold z
          rw [← Nat.add_assoc]
          unfold F at m
          omega
        by_cases stop : y (C+i+1)<C
        · apply r.1
          unfold z
          rw [← Nat.add_assoc]
          omega
        have e := h.inside (C+i) (by omega) (by omega)
        have q := R.prefixSum D k (z i) (by change _<N;omega)
        change R.s (C+z i)=_ at q
        rw [show C+z i=(y (C+i)).toNat by unfold z;omega,R.small D (by omega)] at q
        apply a.2.2 _ t
        · intro _
          obtain ⟨m,p⟩ := h.aligned (C+i) (by omega) (by omega)
          exact ⟨m,by unfold z;omega⟩
        unfold z
        rw [← Nat.add_assoc]
        unfold F z at *
        omega
    have e := late N (by omega) (by omega)
    have t := (hf N (by omega)).2.1 _ e
    unfold z at t
    rw [eq,show k.succ-1=k by omega]
    change 2*y (C+N)+(N:Int)≤_
    omega

theorem lagCap {k : Nat} (hk : 5≤k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (b^k)+((b^(k-1):Nat):Int) ≤ 2*((b^k:Nat):Int) := by
  by_cases u : k≤28
  · have := R.lagBase hk u h
    have := R.double (by omega : 3<k-1)
    have := R.double (by omega : k-1<k)
    unfold B at *
    omega
  exact R.lagHigh (by omega) h

end ZeroCycle.Short.Radix

import ZeroCycle.Short.Blocks
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k h H U J : Nat}

theorem Scene.through (c : R.Scene k h H U J) (x : Nat) (hx : x≤D*(b^h*b^h)) (ph : R.EqD x 1) :
    R.Landed h U x := by
  have a := c.large
  have entryBound (i : Nat) (l : i<D*(b^h*b^h)) : R.s i + R.drift h ≤ b^h+D*h+D+1 := by
    have p := R.digitUnder (d:=D) (k:=h+h) (x:=i) (by rw [R.base];omega) (by rwa [Nat.pow_add])
    rw [Nat.mul_add] at p
    unfold drift
    omega
  obtain ⟨u,hu,e⟩ := R.entry (Or.inl (by unfold drift;omega)) hx entryBound
  have clean := R.reachPhase (by omega) e ph
  apply R.land e
  rw [show D*(b^h*b^h)+u=R.row h D 0 u by unfold row;rw [Nat.add_zero,Nat.mul_assoc];omega] at clean ⊢
  by_cases low : u < b^h
  · have t : (u:Int)=R.mirror h (b^h-1-u : Nat) := by unfold mirror;omega
    rw [t] at clean ⊢
    exact R.neutralStart c _ (by omega) clean
  have eq : (u:Int)=((b^h:Nat):Int)+(u-b^h:Nat) := by omega
  rw [eq,R.shiftRow] at clean ⊢
  exact R.neutralBound c 0 (R.pow_pos _) _ (by omega) (by omega) clean

theorem Scene.lastEntry (c : R.Scene k h H U J) {y : Int} (hy : R.Band h U y) :
    ∃ z : Int, -1-(U:Int)-(D*h:Nat)-1 ≤ z ∧ z≤(D*h:Nat) ∧
      R.T (R.drift h) (R.row h (b+1) 0 y) = R.row h (b+1) 1 z := by
  have l := c.large
  have u := c.close
  have le := R.pow_mono (by omega : h-1≤h)
  unfold Band at hy
  by_cases pos : 0≤y
  · have d := R.lowDigits (k+1) y.toNat (by rw [R.prefixPower,← c.eq];omega)
    rw [Nat.mul_succ] at d
    refine ⟨_,?_,?_,R.rowPositive (by omega) R.finalPrefix (R.pow_pos h) pos (by omega)⟩
    · omega
    rw [R.s_zero]
    unfold F
    omega
  have t := R.negRow (by omega) R.activePrefix (by omega : b^h-1<b^h)
    (by omega : -(b^h:Nat)≤y) (by omega)
  rw [show b^h-1+1=b^h by omega,← R.shiftRow h b (b^h),R.shiftBlock,
    R.shiftBlock,R.shiftRow] at t
  have e := R.complement h 0 (R.pow_pos _)
  rw [Nat.sub_zero,R.s_zero] at e
  have g := R.lowDigits h (-1-y).toNat (by omega)
  exact ⟨_,by unfold F;omega,by omega,t⟩

theorem Scene.finalShift (_c : R.Scene k h H U J) (i t : Nat) (e : i+1+t+1=b^h) (x : Int) :
    R.shift h i 0 x = R.update (D*h) 1 t x := by
  have a := R.complement h i (by omega)
  have g := R.complement h (i+1) (by omega)
  rw [show b^h-1-i=t+1 by omega] at a
  rw [show b^h-1-(i+1)=t by omega] at g
  unfold shift update F
  split <;> omega

end ZeroCycle.Short.Radix

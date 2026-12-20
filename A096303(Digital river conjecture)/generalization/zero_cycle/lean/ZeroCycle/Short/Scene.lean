import ZeroCycle.Short.Geometry
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

structure Scene (k h H U J : Nat) : Prop where
  hk : b^R.B≤k
  eq : h=b^k
  size : R.Size h H U J

theorem tall (k : Nat) (hk : b^R.B≤k) : 32*(D*k)+32*D+128≤b^k := by
  have d := R.veryBig k hk
  have l := R.huge (k-1) (by omega)
  have a := Nat.mul_le_mul_left D (show 32*k+64≤b^(k-1) by omega)
  have g := Nat.mul_le_mul_right (b^(k-1)) (show D≤b by rw [R.base];omega)
  rw [Nat.mul_comm b,← Nat.pow_succ,show (k-1).succ=k by omega] at g
  rw [Nat.mul_add,Nat.mul_left_comm D] at a
  have := R.low
  omega

variable {R} {k h H U J : Nat}

theorem Scene.large (c : R.Scene k h H U J) :
    32*(D*k)+32*D+128 ≤ h ∧ 32*(D*h)+32*D+128 ≤ b^h ∧
    10000 ≤ k ∧ 10000 ≤ h ∧ 100*D≤k ∧ 100*D≤h ∧ h≤D*h ∧ 5≤D := by
  have a := R.veryBig k c.hk
  have g := R.tall k c.hk
  rw [← c.eq] at g
  have t := Nat.le_mul_of_pos_left k R.dPos
  have p := R.tall h (by have := c.hk;omega)
  have u := Nat.le_mul_of_pos_left h R.dPos
  have := R.low
  omega

theorem Scene.bound (c : R.Scene k h H U J) :
    ∃ g : Nat → Nat, ∀ t, D*k+2*D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x≤g (t+1), R.F x+2*D≤g t+R.s t := by
  obtain ⟨V,a,rev⟩ := R.unphasedExp k c.hk
  rw [← c.eq] at a
  obtain ⟨g,hg⟩ := rev _ (Int.le_refl _)
  refine ⟨g,fun t => ⟨(hg t).1,by have := hg t;omega,?_⟩⟩
  intro x hx
  have := (hg t).2.2 x hx (by intro;contradiction)
  omega

theorem Scene.growth (c : R.Scene k h H U J) (g : Nat → Nat)
    (hg : ∀ t, D*k+2*D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x≤g (t+1), R.F x+2*D≤g t+R.s t)
    (t x : Nat) (hx : x≤D*h+g (t+1)) : R.F x+D ≤ D*h+g t+R.s t := by
  have a := c.large
  have d := R.base
  have l := hg t
  by_cases low : x<D*h
  · have bnd := R.digitUnder (d:=D) (k:=k) (by omega) (x:=x) (by rw [← c.eq];omega)
    unfold F;omega
  have p := R.prefixSum D k 0 (R.pow_pos _)
  rw [← c.eq,Nat.add_zero,R.small D (by omega),R.s_zero,Nat.add_zero] at p
  have eq := R.subadd (D*h) (x-D*h)
  rw [Nat.add_sub_of_le (by omega : D*h≤x),p] at eq
  have := l.2.2 (x-D*h) (by omega)
  unfold F at *
  omega

theorem Scene.close (c : R.Scene k h H U J) :
    H≤U ∧ 8*(U+1)≤b^(h-1) ∧ J<b^h ∧ 4*(J+R.startup+5)*(D*h+2*D+1)≤b^(h-3) := by
  have := c.large
  have u := c.size.bounds (by omega)
  exact ⟨u.2.2,u.1,u.2.1,c.size.delay⟩

end ZeroCycle.Short.Radix

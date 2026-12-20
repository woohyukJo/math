import ZeroCycle.Short.Power
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem fwdMono {H U A C : Nat} (f : R.Fwd H U) (l : A≤H) (u : U≤C) :
    R.Fwd A C := by
  intro c
  obtain ⟨g,h⟩ := f c
  refine ⟨g,fun i hi => ?_⟩
  obtain ⟨p,q,d⟩ := h i hi
  exact ⟨fun x hx => p x (by omega), fun x hx => Nat.le_trans (q x hx) u, d⟩

theorem powStrict {i j : Nat} (h : i<j) : b^i < b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem double {i j : Nat} (h : i<j) : 2*b^i < b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem baseGrowth' : b^7+D*8*b^4 < b^8 := by
  have l : b^3+D*8 < b^4 := by
    have := R.squareLarge
    have := R.Blarge
    have := R.Llarge
    change R.B + _ < _
    omega
  have h := Nat.mul_lt_mul_of_pos_right l (R.pow_pos 4)
  rw [Nat.add_mul,← Nat.pow_add,← Nat.pow_add] at h
  exact h

theorem midFwd : R.Fwd (b^7) (b^9) := by
  have a : 2*R.B < b^8 := R.double (by decide : 3<8)
  have r := R.liftFwd _ _ _ _ _ R.baseGrowth' (by unfold floor H;have := R.base;omega)
    a R.starCycle
  exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by decide : 8<9);omega)

theorem linearGrowth (n : Nat) (hn : 3≤n) : 16*n+16 < b^n := by
  induction hn with
  | refl => change _ < R.B;have := R.Blarge;have := R.squareLarge;have := R.low;omega
  | @step n _ ih =>
    have := Nat.mul_le_mul_left (b^n) R.large
    rw [Nat.pow_succ];omega

theorem forward (p : Nat) (hp : 3 ≤ p) : R.Fwd (b^p) (b^(4*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : p≤7
    · exact R.fwdMono R.midFwd (R.pow_mono sm) (R.pow_mono (by omega))
    let q := (p+4)/4
    let j := 3*p+1
    let a := 4*p-1
    have l : 1+D*a ≤ b^q := by
      by_cases e : q=3
      · rw [e]
        change _ ≤ R.B
        have := Nat.mul_le_mul_left D (by unfold a q at *;omega : a≤43)
        have := R.squareLarge
        have := R.Blarge
        by_cases low : D≤5
        · omega
        have g := Nat.mul_le_mul_right R.M (by have := R.base;omega : 7≤b)
        rw [← R.Bmul] at g
        omega
      have aux := R.linearGrowth (q-1) (by unfold q at *;omega)
      have b1 := Nat.mul_le_mul_left D (by unfold a q at *; omega : a+1 ≤ b^(q-1))
      have b2 := Nat.mul_le_mul_right (b^(q-1)) (by have := R.base;omega : D≤b)
      rw [Nat.mul_comm b,← Nat.pow_succ,show (q-1).succ=q by unfold q;omega] at b2
      rw [Nat.mul_succ] at b1
      have := R.dPos
      omega
    have t : b^p+D*a*b^j < b^a := by
      have w := R.pow_mono (by unfold j;omega : p≤j)
      have z := Nat.mul_le_mul_right (b^j) l
      rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add] at z
      have := R.powStrict (by unfold q j a;omega : q+j<a)
      omega
    have cyc := R.closeCycle (ih q (by unfold q;omega) (by unfold q;omega)) (by unfold q;omega)
      (by unfold q j;omega : 2*(4*q)+1≤j)
    have u := R.powStrict (by unfold q a;omega : 4*q<a)
    have r := R.liftFwd _ _ _ _ _ t (by omega) u cyc
    exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by unfold a;omega : a<4*p);omega)

theorem latePower (p : Nat) (hp : 3≤p) :
    R.Late (b^p) (b^(4*p)) (b^(8*p+1)) :=
  R.lateCycle (R.closeCycle (R.forward p hp) (by omega) (by omega)) 0

end ZeroCycle.Short.Radix

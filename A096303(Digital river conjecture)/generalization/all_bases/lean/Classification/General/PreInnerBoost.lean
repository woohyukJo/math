import Classification.General.PreInnerLag
import Classification.General.PreInnerStride

/-!
At a large multiple I of the current time shift U, removing the state
prefix b(I−2U) creates a coefficient boost. As soon as bI is attained,
the next shifted barrier can start. There is no need to wait at bI.
-/
namespace Classification.General.PreInner

open Barrier Reverse

variable {b n i a ℓ v I s U j w Z : Nat} {x : Nat → Int} {A : Int}

theorem boost_digits (hb : 11 ≤ b) (hℓ : 1 ≤ ℓ) (ha : 0 < a)
    (clock : I = a*b^(ℓ+v)) (shift : U = b^v)
    (loc : Z + 2*(b*U) = b*I) (hw : w < 2*(b*U)) (hj : j < U) :
    digits b (I+j)+(b-1)*ℓ+digits b w ≤ digits b (Z+w)+digits b j+2 := by
  have hb' : 2 ≤ b := by omega
  have hu : b*U = b^(v+1) := by rw [shift,Nat.pow_succ']
  have hi : b*I = a*b^(ℓ+(v+1)) := by
    rw [clock,Nat.mul_left_comm,← Nat.pow_succ',← Nat.add_assoc]
  have fit : 2*(b*U) ≤ b^(ℓ+(v+1)) := by
    rw [hu,Nat.pow_add b ℓ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hb' (by
      have := Nat.pow_le_pow_right (by omega : 0 < b) hℓ
      rwa [Nat.pow_one] at this))
  have room : U ≤ b^(ℓ+v) := by
    rw [shift]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have old := digits_before_boundary hb' ha (ℓ+(v+1)) (2*(b*U)-1-w) (by omega)
  rw [← hi,show b*I-1-(2*(b*U)-1-w) = Z+w by omega,Nat.mul_add] at old
  have new := digits_before_boundary hb' (by decide : 0 < 2) (v+1) (2*(b*U)-1-w)
  by_cases low : w < b*U
  · have after : digits b (Z+w) + digits b (b*U-1-w) =
        digits b (a-1)+(b-1)*(ℓ+(v+1))-1 := by
      have cut : 2*(b*U)-1-w = 1*b^(v+1)+(b*U-1-w) := by rw [← hu, Nat.one_mul]; omega
      rw [cut, digits_prefix hb' _ _ _ (by omega),digits_small hb' 1 (by omega)] at old
      rw [Nat.mul_add]
      omega
    have pay := digits_complement hb' (v+1) w (by omega)
    rw [← hu] at pay
    have prior := Reverse.digits_add_power hb' 0 (a-1)
    rw [Nat.pow_zero,Nat.add_sub_of_le ha] at prior
    rw [clock, digits_prefix hb' _ _ _ (by omega)]
    rw [Nat.mul_add] at after
    omega
  have de := new (by omega)
  rw [← hu, show 2*(b*U)-1-(2*(b*U)-1-w) = w by omega,
    digits_small hb' (2-1) (by omega)] at de
  have prior := Reverse.digits_add_power hb' 0 (a-1)
  rw [Nat.pow_zero,Nat.add_sub_of_le ha] at prior
  rw [clock, digits_prefix hb' _ _ _ (by omega)]
  omega

theorem Run.boost (R : Run b n i (b^(n-1)) A x) (hb : 11 ≤ b)
    (hℓ : 1 ≤ ℓ) (high : ↑(8*b^3 : Nat)+2 ≤ A+↑((b-1)*ℓ))
    (ha : 0 < a) (clock : I = a*b^(ℓ+(v+2)))
    (start : i ≤ I) (span : I+b^(v+1) < b^(n-1))
    (loc : Z + 2*(b*b^(v+2)) = b*I) (ready : (Z : Int) ≤ x I) :
    ∃ t, I ≤ t ∧ t ≤ I+b^(v+1) ∧ ↑(b*I : Nat) ≤ x t := by
  let y := fun j => x (I+j)-↑Z
  have len : 2*b^v+1 ≤ b^(v+1) := by
    have := Nat.mul_le_mul_right (b^v) hb
    have := Nat.pow_pos (by omega : 0 < b) (n := v)
    rw [Nat.pow_succ']
    omega
  have room : b^(v+1) < b^(v+2) := Nat.pow_lt_pow_succ (by omega)
  have width : b^(v+3) = b*b^(v+2) := Nat.pow_succ'
  have ok : 0 ≤ y 0 := by unfold y; rw [Nat.add_zero]; omega
  have step : Lower b (8*b^3) (2*b^(v+3)) (2*b^v) y 0 := by
    intro j _ hj nonneg below
    have small : (y j).toNat < 2*(b*b^(v+2)) := by rw [← width]; omega
    have cost := boost_digits hb hℓ ha clock rfl loc small (by omega : j < b^(v+2))
    have prev : x (I+j) = ↑(Z+(y j).toNat) := by unfold y at *; omega
    have eq : (x (I+j)).toNat = Z+(y j).toNat := by omega
    rw [← eq] at cost
    have move := R.step (I+j) (by omega) (by omega)
    rw [Chart.raw, if_pos (by dsimp; omega), Chart.positive] at move
    dsimp only at move
    rw [show y (j+1) = x (I+j+1) - ↑Z by unfold y; rw [Nat.add_assoc]]
    omega
  obtain ⟨j,_,hj,hit,_⟩ := Stride.speed hb (Nat.le_refl _) (by decide : 1 ≤ 2)
    (by omega) (Nat.zero_le _) ok (by unfold Stride.Ready; rw [Nat.mul_zero]; omega) step
  rw [width] at hit
  unfold y at hit
  exact ⟨I+j,by omega,by omega,by omega⟩

/-- At each step the remaining time reserve is one aligned block.
Its length drops by a factor b when the shift drops by a factor b. -/
theorem Run.shorten (R : Run b n i (b^(n-1)) A x) (hb : 11 ≤ b)
    (hA : ↑(margin b)+1 ≤ A) (hℓ : 1 ≤ ℓ) (high : ↑(8*b^3 : Nat)+2 ≤ A+↑((b-1)*ℓ))
    {stop : Nat} (endpt : stop < b^(n-1))
    (launch : Launch b (b^v) s x) (start : i ≤ s) (before : s ≤ I)
    (aligned : b^(ℓ+v) ∣ I) (space : I+b^(ℓ+v) ≤ stop) :
    ∃ r u, b^r ≤ b*(4*n+4) ∧ i ≤ u ∧ u ≤ stop ∧ Launch b (b^r) u x := by
  induction v using Nat.strongRecOn generalizing s I with
  | ind v ih =>
    by_cases done : b^v ≤ b*(4*n+4)
    · exact ⟨v,s,done,start,by omega,launch⟩
    have small := Nat.mul_le_mul_left b (by omega : 1 ≤ 4*n+4)
    rw [Nat.mul_one] at small
    have hv : 2 ≤ v := by
      by_cases h : v ≤ 1
      · have := Nat.pow_le_pow_right (by omega : 0 < b) h
        rw [Nat.pow_one] at this
        omega
      omega
    obtain ⟨r,e⟩ := Nat.le.dest hv
    rw [Nat.add_comm] at e
    subst v
    obtain ⟨a,ha⟩ := aligned
    rw [Nat.mul_comm] at ha
    have pos : 0 < a := by
      have t := launch.time
      have p := Nat.pow_pos (by omega : 0 < b) (n := r+2)
      by_cases z : a = 0
      · rw [z,Nat.zero_mul] at ha
        omega
      omega
    have half : 2*b^(r+2) ≤ I := by
      have cap := Nat.le_mul_of_pos_left (b^(ℓ+(r+2))) pos
      rw [← ha, Nat.pow_add b ℓ] at cap
      have le := Nat.pow_le_pow_right (by omega : 0 < b) hℓ
      rw [Nat.pow_one] at le
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) cap
    have full : 2*(b*b^(r+2)) ≤ b*I := by
      have := Nat.mul_le_mul_left b half
      rwa [Nat.mul_left_comm] at this
    have sub := Nat.mul_le_mul_left b launch.time
    have cost := Nat.mul_le_mul_left b before
    obtain ⟨k,hk,_,_,line⟩ := R.shift hb hA rfl launch start before (by omega)
    rw [Nat.mul_sub] at line
    have gap := Nat.mul_le_mul_left b (by omega : 4+3*k ≤ 4*n+4)
    rw [Nat.mul_add b 4, Nat.mul_comm b 4, Nat.mul_left_comm b 3] at gap
    have minor := Nat.mul_le_mul_right k (Nat.sub_le b 1)
    have big := Nat.le_mul_of_pos_left (b^(r+2)) (by omega : 0 < b)
    let Z := b*I-2*(b*b^(r+2))
    have ready : (Z : Int) ≤ x I := by unfold Z; omega
    have cover : b^(r+1) ≤ b^(ℓ+(r+1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have two : b^(ℓ+(r+1))+b^(ℓ+(r+1)) ≤ b^(ℓ+(r+2)) := by
      rw [show ℓ+(r+2)=(ℓ+(r+1))+1 by omega, Nat.pow_succ']
      have := Nat.mul_le_mul_right (b^(ℓ+(r+1))) hb
      omega
    obtain ⟨t,ht,finish,hit⟩ := R.boost hb hℓ high pos ha (by omega) (by omega)
      (Nat.sub_add_cancel full) ready
    have next : Launch b (b^(r+1)) t x := by
      have lt : b^(r+1) < b^(r+2) := Nat.pow_lt_pow_succ (by omega)
      have := Nat.mul_le_mul_left b finish
      rw [Nat.mul_add] at this
      exact ⟨by omega,by omega,by omega⟩
    have align : b^(ℓ+(r+1)) ∣ I+b^(ℓ+(r+1)) := by
      apply Nat.dvd_add _ (Nat.dvd_refl _)
      rw [ha]
      exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b (by omega)) _
    exact ih (r+1) (by omega) next (by omega) (by omega) align (by omega)

end Classification.General.PreInner

import Classification.General.PreInnerBoost

/-!
Removing the initial signed delay. After adding V to the state,
the part below zero has an ordinary lower estimate. Every subsequent
negative excursion starts at linear deficit, so two steps at the
next power clock suffice to launch the shifted barrier.
-/
namespace Classification.General.PreInner

open Barrier Reverse

variable {b n i j t u v k s : Nat} {x : Nat → Int} {A : Int}

theorem Run.negative (R : Run b n i (b^(n-1)) A x) (hl : i ≤ t)
    (hu : t < b^(n-1)) (neg : x t < 0) :
    x (t+1) = x t + ↑((b-1)*n) + A - digits b (t+1) - digits b (-1-x t).toNat := by
  have e := R.step t hl hu
  rw [Chart.raw, if_neg (by simpa using neg), Chart.negative] at e
  dsimp only at e
  omega

theorem Run.cross_zero (R : Run b n i (b^(n-1)) A x) (hb : 11 ≤ b)
    (hA : ↑(margin b)+1 ≤ A) (hv : 6 ≤ v) (hn : v < n)
    (hi : i ≤ b^v) (endpt : b^(v+1) < b^(n-1))
    (initial : -↑(b^v : Nat) ≤ x (b^v)) :
    ∃ t, i ≤ t ∧ t ≤ b^(v+1) ∧ 0 ≤ x t := by
  have hb' : 2 ≤ b := by omega
  let y := fun j => x (b^v+j) + ↑(b^v : Nat)
  have h : b^(v-1) < b^v := by
    have e : b^(v-1) < b^(v-1+1) := Nat.pow_lt_pow_succ hb'
    rwa [Nat.sub_add_cancel (by omega)] at e
  have size : b^v+b^v ≤ b^(v+1) := by
    rw [Nat.pow_succ']
    have := Nat.mul_le_mul_right (b^v) hb
    omega
  have steps : Lower b (margin b) (1*b^v) (1*b^(v-1)) y 0 := by
    intro j _ hj nonneg below
    rw [Nat.one_mul] at hj below
    have eq : (-1-x (b^v+j)).toNat = b^v-1-(y j).toNat := by unfold y at *; omega
    have cost := digits_complement hb' v (y j).toNat (by omega)
    rw [← eq] at cost
    have sum := Reverse.digits_add_power hb' v (j+1)
    have one := Reverse.digits_add_power hb' 0 j
    rw [Nat.pow_zero, Nat.add_comm] at one
    have extra := Nat.mul_le_mul_left (b-1) hn
    rw [Nat.mul_succ] at extra
    have neg : x (b^v+j) < 0 := by unfold y at below; omega
    have move := R.negative (by omega) (by omega) neg
    rw [Nat.add_assoc] at move
    have old : y j = x (b^v+j) + ↑(b^v : Nat) := rfl
    have next : y (j+1) = x (b^v+(j+1)) + ↑(b^v : Nat) := rfl
    omega
  obtain ⟨j,_,hj,hit,_⟩ := Barrier.speed hb (Nat.le_refl (margin b)) (by decide : 1 ≤ 1)
    (by omega) hv (by decide : 0 ≤ 2) (by unfold y; rw [Nat.add_zero]; omega) steps
  rw [Nat.one_mul] at hj hit
  unfold y at hit
  exact ⟨b^v+j,by omega,by omega,by omega⟩

/-- Only fresh deficits occur after the first nonnegative value. -/
theorem Run.fresh (R : Run b n i (b^(n-1)) A x) (hb : 3 ≤ b) (hA : 0 ≤ A)
    (hn : 1 ≤ n) (start : i ≤ s) (pos : 0 ≤ x s)
    (rev : Reverse.Bounded b (-A) ((b-1)*n) ((b-1)*n+n))
    (room : (b-1)*n+n ≤ b^n) (hl : s ≤ t) (hu : t < b^(n-1)) :
    -↑((b-1)*n+n) ≤ x t := by
  have hb' : 2 ≤ b := by omega
  have width : b^n = b*b^(n-1) := by
    rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  have high := Nat.mul_le_mul_right (b^(n-1)) hb
  have track : Reach b (-A) ((b-1)*n) (b^n-1-t) (Chart.deficit ⟨t,x t⟩) := by
    obtain ⟨r,rfl⟩ := Nat.le.dest hl
    clear hl
    induction r with
    | zero =>
      apply Reach.start
      simp only [Chart.deficit, Nat.add_zero]
      omega
    | succ r ih =>
      rw [show s+r.succ=s+r+1 by omega] at hu ⊢
      have prev := ih (by omega)
      have e := R.step (s+r) (by omega) (by omega)
      by_cases low : x (s+r) < 0
      · have move := R.negative (by omega) (by omega) low
        have pay := digits_complement hb' n (s+r+1) (by omega)
        rw [show b^n-1-(s+r)=b^n-1-(s+r+1)+1 by omega] at prev
        apply prev.step
        simp only [Chart.deficit]
        omega
      rw [Chart.raw, if_pos (by simpa using low), Chart.positive] at e
      dsimp only at e
      have cost := digits_power_bound hb' (by omega : s+r < b^n)
      apply Reach.start
      simp only [Chart.deficit]
      omega
  have := track.bound rev
  simp only [Chart.deficit] at this
  omega

theorem Run.first_launch (R : Run b n i (b^(n-1)) A x) (hb : 11 ≤ b)
    (hA : ↑(margin b)+1 ≤ A) (hv : 6 ≤ v) (hn : v < n)
    (hi : i ≤ b^v) (endpt : b^(v+1)+2 < b^(n-1))
    (initial : -↑(b^v : Nat) ≤ x (b^v))
    (rev : Reverse.Bounded b (-A) ((b-1)*n) ((b-1)*n+n))
    (room : (b-1)*n+n < b^(n/4)) :
    ∃ t, i ≤ t ∧ t ≤ b^(v+1)+2 ∧ Launch b (b^(v+1)) t x := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨s,hs,hs',pos⟩ := R.cross_zero hb hA hv hn hi (by omega) initial
  let U := b^(v+1)
  have wide := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : n/4 ≤ n)
  have floor (t : Nat) (hl : U ≤ t) (hu : t ≤ U+1) : -↑((b-1)*n+n) ≤ x t :=
    R.fresh (by omega) (by omega) (by omega) hs pos rev (by omega) (by unfold U at *; omega)
      (by unfold U at *; omega)
  have rise (t : Nat) (hl : U ≤ t) (hu : t ≤ U+1) (neg : x t < 0) :
      x t + ↑((b-1)*n) - ↑((b-1)*(n/4)) ≤ x (t+1) := by
    have := floor t hl hu
    have cost := digits_power_bound hb' (by omega : (-1-x t).toNat < b^(n/4))
    have pay := Reverse.digits_add_power hb' (v+1) (t+1-U)
    rw [show b^(v+1)+(t+1-U)=t+1 by change U+(t+1-U)=_; omega,
        digits_small hb' (t+1-U) (by omega)] at pay
    have e := R.negative (by unfold U at *; omega) (by unfold U at *; omega) neg
    have : 9 ≤ margin b := by unfold margin; omega
    omega
  have found : ∃ t, U ≤ t ∧ t ≤ U+2 ∧ 0 ≤ x t := by
    by_cases h : 0 ≤ x U
    · exact ⟨U,by omega,by omega,h⟩
    by_cases h' : 0 ≤ x (U+1)
    · exact ⟨U+1,by omega,by omega,h'⟩
    have e := rise U (by omega) (by omega) (by omega)
    have e' := rise (U+1) (by omega) (by omega) (by omega)
    have low := floor U (by omega) (by omega)
    have le := Nat.mul_le_mul_left (b-1) (by omega : 4*(n/4) ≤ n)
    rw [Nat.mul_left_comm] at le
    have big := Nat.mul_le_mul_right n (by omega : 10 ≤ b-1)
    exact ⟨U+1+1,by omega,by omega,by omega⟩
  obtain ⟨t,l,d,z⟩ := found
  have := Nat.mul_le_mul_left b d
  rw [Nat.mul_add,Nat.mul_two] at this
  have : s ≤ U := hs'
  exact ⟨t,by omega,d,⟨l,z,by change ↑(b*t : Nat) ≤ x t + ↑(b*U : Nat) + _; omega⟩⟩

end Classification.General.PreInner

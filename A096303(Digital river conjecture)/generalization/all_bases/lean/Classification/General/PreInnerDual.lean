import Classification.General.PreInnerToll

/-!
In the late comparison add (b−j)b^k to the state and subtract b−j
from the coefficient. No input can generate a carry in the added digit.
The resulting first hit is a hit of a pure power with the same phase.
-/
namespace Classification.General.PreInner

open Projection

variable {b i k j d C : Nat} {A a : Int}

private theorem negligible (hb : 2 ≤ b) (C : Nat) :
    ∃ N, ∀ k ≥ N, C*((k+1)*(k+1)) < b^(k+1) := by
  obtain ⟨M,hM⟩ := affine_pow hb (2*C) (2*C)
  obtain ⟨L,hL⟩ := affine_pow hb 2 2
  refine ⟨M+M+L+L,?_⟩
  intro k hk
  have left : C*(k+1) < b^(k/2) := by
    have h := hM (k/2) (by omega)
    have := Nat.mul_le_mul_left C (by omega : k+1 ≤ 2*(k/2)+2)
    rw [Nat.mul_add C (2*(k/2)) 2, Nat.mul_left_comm C 2,Nat.mul_comm C 2] at this
    rw [Nat.mul_assoc] at h
    omega
  have right : k+1 < b^(k+1-k/2) := by have := hL (k+1-k/2) (by omega); omega
  have := Nat.mul_lt_mul_of_lt_of_lt left right
  rwa [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)] at this

/-- These estimates are uniform for all later coefficients. Below one
fixed negative price the linear peak bound is stronger. The remaining
coefficients form a finite interval. -/
private theorem upper_prices (hb : 3 ≤ b) (hj : j ≤ b) (hd : d < b)
    (late : ∀ a ≤ A+1, Toll b (a-↑(b-j : Nat)) d b (b-j)) :
    ∃ N, ∀ k ≥ N, ∀ a ≤ A+1, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
      d*b^k ≤ lo → lo < hi → hi ≤ b^(k+1) → x lo ≤ (k+1)*(k+1) →
      BeforeTop b a (j*b^(k+1)) lo hi x → StableNonzero b p →
      PortionPhase b a lo hi x p → x hi < j*b^(k+1) := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨f,C,_,floor⟩ := exists_floor hb
  obtain ⟨L,hL⟩ := negligible hb' C
  let M := (A+1-f).toNat
  let coeff := fun r : Fin M => A+1-(r.val : Int)
  have each (r : Fin M) : ∃ N, ∀ k ≥ N, Out b (coeff r-↑(b-j : Nat)) d b (b-j) k :=
    Toll.eventual hb hd (Nat.le_refl _) (by omega) (late (coeff r) (by unfold coeff; omega))
  obtain ⟨N,hN⟩ := Classical.axiomOfChoice each
  obtain ⟨U,hU⟩ := fin_bound N
  refine ⟨L+U,?_⟩
  intro k hk a ha lo hi x p start lt limit init top stable phase
  have pos : 0 < j := by
    by_cases h : j = 0
    · have := top.below lo (Nat.le_refl _) lt
      rw [h, Nat.zero_mul] at this
      omega
    omega
  by_cases low : a ≤ f
  · have peak := floor low (Nat.le_of_lt lt) init top.portion
    exact Nat.lt_of_le_of_lt peak (Nat.lt_of_lt_of_le (hL _ (by omega)) (Nat.le_mul_of_pos_left _ pos))
  let r : Fin M := ⟨(A+1-a).toNat,by unfold M; omega⟩
  have key : coeff r = a := by unfold coeff r; dsimp; omega
  apply Nat.lt_of_not_ge
  intro hit
  let Y := (b-j)*b^(k+1)
  have width : Y+j*b^(k+1) = b^(k+2) := by
    unfold Y
    rw [← Nat.add_mul,Nat.sub_add_cancel hj,Nat.pow_succ' (n := k+1)]
  have carry (t : Nat) (hl : lo ≤ t) (hu : t < hi) : Y+x t < b^(k+2) := by
    have := top.below t hl hu
    omega
  obtain ⟨step,normal⟩ := WidePrice.add_head (k := k+1) hb' top.portion phase carry
    (b-j) rfl (by omega)
  have wide : b^(k+1) < b^(k+2) := Nat.pow_lt_pow_succ hb'
  have crossing : PortionHit b (a-↑(b-j : Nat)) (b^(k+2)) lo hi (fun t => Y+x t)
      (b^(k+2)-hi) (Y+x hi-b^(k+2)) :=
    ⟨lt,step,carry,by omega,by omega⟩
  rw [← key] at crossing normal
  exact hN r k (Nat.le_trans (hU r) (by omega)) crossing stable normal start (by rw [← Nat.pow_succ']; exact limit)
    (by change Y+x lo ≤ Y+(k+1)*(k+1); omega)

theorem dual (hb : 3 ≤ b) (hj : 0 < j) (hj' : j < b) (hd : 0 < d) (hd' : d < b)
    (first : Toll b A 0 d j)
    (late : ∀ a ≤ A+1, Toll b (a-↑(b-j : Nat)) d b (b-j)) :
    Coarse b A := by
  obtain ⟨L,left⟩ := first.eventual hb hd (by omega) (by omega)
  obtain ⟨U,right⟩ := upper_prices hb (by omega : j ≤ b) hd' late
  refine ⟨L+U+1,?_⟩
  intro k hk
  have large : j*b^k < b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hj' (Nat.pow_pos (by omega))
  refine ⟨d*b^(k-1),j*b^k,Nat.le_mul_of_pos_left _ hj,large,?_⟩
  obtain ⟨r,e⟩ := Nat.le.dest (by omega : 1 ≤ k)
  rw [Nat.add_comm] at e
  subst k
  rw [Nat.add_sub_cancel]
  constructor
  · intro lo hi x p lt limit init top stable phase hit
    apply Nat.le_of_not_gt
    intro early
    have wide : b^(r+1) < b^(r+2) := Nat.pow_lt_pow_succ (by omega)
    change b^(r+2) ≤ x hi at hit
    have crossing : PortionHit b A (b^(r+2)) lo hi x (b^(r+2)-hi) (x hi-b^(r+2)) :=
      ⟨lt,top.portion,top.below,by omega,by omega⟩
    exact left r (by omega) crossing stable phase (by rw [Nat.zero_mul]; omega)
      (by omega) (by omega)
  intro a lo hi x p ha
  exact right r (by omega) a ha

end Classification.General.PreInner

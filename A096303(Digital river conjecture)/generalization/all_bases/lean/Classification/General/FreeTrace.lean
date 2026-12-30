import Classification.General.Layout
import Classification.General.Prelude

/-! A common list of translations on a decreasing interval of indices.
Only indices not divisible by b may carry a nonzero translation. -/
namespace Classification.General

variable {b M n j l : Nat}

def FreeTrace (b j l : Nat) {M : Nat} (x y : Fin M → Nat) : Prop :=
  l ≤ j ∧ ∃ (T : Nat → Int) (r : Nat → Fin M → Nat),
    r j = x ∧ r l = y ∧
    ∀ i, l < i → i ≤ j → (((b-1 : Nat) : Int) ∣ T i) ∧
        (b ∣ i → T i = 0) ∧
        ∀ t, (r (i-1) t : Int) = (step b 0 (r i t) : Int) + T i

namespace FreeTrace

variable {x y z : Fin M → Nat}

theorem refl (x : Fin M → Nat) (b j : Nat) : FreeTrace b j j x x :=
  ⟨Nat.le_refl _, fun _ => 0, fun _ => x, rfl, rfl, fun _ h h' => by omega⟩

theorem one {T : Int} (hj : 0 < j) (hd : ((b-1 : Nat) : Int) ∣ T)
    (hs : b ∣ j → T = 0) (h : ∀ t, (y t : Int) = (step b 0 (x t) : Int) + T) :
    FreeTrace b j (j-1) x y := by
  refine ⟨by omega, fun _ => T, fun i => if i=j then x else y, if_pos rfl,
    if_neg (by omega), ?_⟩
  intro i l r
  rw [show i = j by omega]
  exact ⟨hd, hs, by simpa only [if_pos rfl, if_neg (show j-1 ≠ j by omega)] using h⟩

theorem trans (a : FreeTrace b j n x y) (c : FreeTrace b n l y z) :
    FreeTrace b j l x z := by
  obtain ⟨hi, T, R, x0, y1, front⟩ := a
  obtain ⟨lo, S, A, y0, z1, back⟩ := c
  let V := fun i => if n < i then T i else S i
  let r := fun i => if n < i then R i else A i
  have left (i) (h : n ≤ i) : r i = R i := by
    by_cases ht : n < i
    · exact if_pos ht
    have e : n = i := by omega
    subst i
    simpa [r] using y0.trans y1.symm
  have right (i) (h : i ≤ n) : r i = A i := if_neg (by omega)
  refine ⟨Nat.le_trans lo hi, V, r, (left j hi).trans x0, (right l lo).trans z1, ?_⟩
  intro i h k
  by_cases e : n < i
  · rw [left i (by omega), left (i-1) (by omega), show V i = T i from if_pos e]
    exact front i e k
  · rw [right i (by omega), right (i-1) (by omega), show V i = S i from if_neg e]
    exact back i h (by omega)
end FreeTrace

/-- The entries in s still need a key-dependent jump. All other entries
have been assigned their fixed high multiple of W. -/
def encoded (v W m : Nat) (s : List (Fin M)) (k x y : Fin M → Nat) (i : Fin M) : Nat :=
  if i ∈ s then x i else k i * W + m*v + y i

def Compatible (m : Nat) (s : List (Fin M)) (k x : Fin M → Nat) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, x i % m = x j % m → k i = k j

theorem cancel_F (hb : 2 ≤ b) {m x y : Nat} (hd : m ∣ b-1)
    (hm : m % 2 = 1) (he : step b 0 x % m = step b 0 y % m) :
    x % m = y % m := by
  apply odd_pow_two_cancel (t := 1) hm
  rw [Nat.pow_one, ← lead_step_mod hb hd, ← lead_step_mod hb hd, he]

private theorem mod_dvd_int {x y D : Nat} (h : x % D = y % D) :
    (↑D : Int) ∣ (x : Int)-y := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, h]

/-- At a reserved pair, the minimum receives a high digit-sum carry.
The other entries keep their excess and the same low correction. -/
theorem FreeTrace.pair (hb : 2 ≤ b) (hj : 2 ≤ j)
    (free : ¬ b ∣ j) (prev : ¬ b ∣ j-1)
    {X Y : Fin M → Nat} {a r d : Nat} (hd : d < b-1) (hm : d = a % (b-1))
    (outputs : ∀ i,
      (step b 0 (X i) = a ∧ Y i = (b-1)*r+2*d) ∨
      ∃ z < b^r, step b 0 (X i) = a+1+z ∧ Y i = step b 0 z + 2*(d+1)) :
    FreeTrace b j (j-2) X Y := by
  let U := (d+1)*b^r
  have hu : 0 < U := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have u0 : digits b U = d+1 := by
    rw [digits_shift hb, digits_small hb _ (by omega)]
  have um : U % (b-1) = (d+1) % (b-1) := by rw [← digits_mod hb U, u0]
  have ma : U % (b-1) = (a+1) % (b-1) := by rw [um, hm, Nat.mod_add_mod]
  let X' := fun i => U-1 + (step b 0 (X i)-a)
  have hstep : FreeTrace b j (j-1) X X' := by
    apply FreeTrace.one (by omega) (mod_dvd_int ma) (fun e => False.elim (free e))
    intro i
    have he : a ≤ step b 0 (X i) := by
      rcases outputs i with ⟨h, _⟩ | ⟨z, _, h, _⟩ <;> omega
    unfold X'
    omega
  refine hstep.trans ?_
  rw [show j-2 = j-1-1 by omega]
  apply FreeTrace.one (by omega) (mod_dvd_int um.symm) (fun e => False.elim (prev e))
  intro i
  rcases outputs i with ⟨h, e⟩ | ⟨z, hz, h, e⟩
  · have low : digits b (U-1) = d+(b-1)*r := by
      have hp : 0 < b^r := Nat.pow_pos (by omega)
      have eq : U-1 = d*b^r+(b^r-1) := by unfold U; rw [Nat.succ_mul]; omega
      have comp := digits_complement hb r 0 hp
      rw [Nat.sub_zero, digits_zero] at comp
      rw [eq, digits_prefix hb _ _ _ (by omega), digits_small hb d (by omega)]
      omega
    have hxi : X' i = U-1 := by unfold X'; rw [h]; omega
    rw [hxi, e, step, low]
    omega
  · have hxi : X' i = U+z := by unfold X'; rw [h]; omega
    have high : digits b (U+z) = d+1+digits b z := by
      unfold U
      rw [digits_prefix hb _ _ _ hz, digits_small hb _ (by omega)]
    rw [hxi, e, step, step, high]
    omega

end Classification.General

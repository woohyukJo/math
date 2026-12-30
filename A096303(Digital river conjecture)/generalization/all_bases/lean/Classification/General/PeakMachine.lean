import Classification.General.PeakUpper

/-! Integer evaluator for the upper word in ShortCarry §1.
The loop keeps one natural number. At the floor it clips within the
current residue class. A failed size test sends the loop to a sentinel
larger than the required terminal bound. -/
namespace Classification.General.PeakWord

def sum4 (b x : Nat) : Nat := x%b + x/b%b + x/(b*b)%b + x/(b*b*b)

def firstAt (b V : Nat) (a p : Int) : Nat :=
  V - (((V : Int)+a-1-p) % ↑(b-1)).toNat

/-- Clip the signed difference u-v to the last admissible height at
the floor when necessary. This avoids signed arithmetic in the loop. -/
def clip (D H u v : Nat) : Nat :=
  if H+v ≤ u then u-v else H-(H+v-u)%D

def advanceAt (b H : Nat) (a : Int) (F : Nat → Nat) (t z : Nat) : Nat :=
  clip (b-1) H (F z + a.toNat) (sum4 b t + (-a).toNat)

def walk (limit : Nat) (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | n+1, t, z => if z < limit then walk limit step n (t+1) (step t z) else limit

def evaluateAt (b H V : Nat) (a p : Int) (limit : Nat) (F : Nat → Nat) (len : Nat) : Nat :=
  walk limit (advanceAt b H a F) len 0 (firstAt b V a p)

structure Envelope (b limit : Nat) (F : Nat → Nat) : Prop where
  dominates : ∀ {z x : Nat}, x < limit → z ≤ x → z%(b-1) = x%(b-1) → z+digits b z ≤ F x
  attained : ∀ {x : Nat}, x < limit → ∃ z ≤ x, z%(b-1) = x%(b-1) ∧ z+digits b z = F x

variable {b z x t limit H V len : Nat} {a p : Int} {F : Nat → Nat}

theorem sum4_eq (hb : 2 ≤ b) (small : x < b^4) : sum4 b x = digits b x := by
  have pos : 0 < b := by omega
  have count : x/b/b/b < b := by
    rw [Nat.div_div_eq_div_mul x b b, Nat.div_div_eq_div_mul x (b*b) b]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos pos pos) pos)).mpr
    rw [Nat.mul_comm b (b*b*b)]
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using small
  rw [sum4, digits_eq hb x, digits_eq hb (x/b), digits_eq hb (x/b/b),
      digits_small hb _ count, Nat.div_div_eq_div_mul x b b, Nat.div_div_eq_div_mul x (b*b) b]
  omega

theorem clip_spec {D H u v : Nat} (hD : 0 < D) (hH : D ≤ H) :
    u ≤ clip D H u v + v ∧ H < clip D H u v + D ∧
      (D : Int) ∣ (clip D H u v : Int) + v - u := by
  unfold clip
  split
  · refine ⟨by omega, by omega, ?_⟩
    rw [show (↑(u-v) : Int)+v-u = 0 by omega]
    exact Int.dvd_zero _
  have := Nat.mod_lt (H+v-u) hD
  have := Nat.mod_add_div (H+v-u) D
  refine ⟨by omega, by omega, ↑((H+v-u)/D), ?_⟩
  rw [← Int.ofNat_mul]
  omega

theorem first_spec (hb : 2 ≤ b) (large : b-1 ≤ V) (a p : Int) :
    V < firstAt b V a p + (b-1) ∧ Chart.Normal b a ⟨0, ↑(firstAt b V a p)⟩ p := by
  let u := (V : Int)+a-1-p
  have hp : (0 : Int) < ↑(b-1) := by omega
  have low := Int.emod_nonneg u (by omega : (↑(b-1) : Int) ≠ 0)
  have high := Int.emod_lt_of_pos u hp
  have eq : (firstAt b V a p : Int) = ↑(V) - u%↑(b-1) := by
    change (↑(V - (u%↑(b-1)).toNat) : Int) = _
    omega
  refine ⟨by omega, ?_⟩
  simp only [Chart.Normal, Chart.phase, Int.ofNat_zero, Int.sub_zero, Int.pow_zero, Int.one_mul]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨u / ↑(b-1), ?_⟩
  have := Int.ediv_add_emod u (↑(b-1))
  unfold u at *
  omega

private theorem same_class (hz : Chart.Normal b a ⟨t, ↑z⟩ p)
    (hx : Chart.Normal b a ⟨t, ↑x⟩ p) : z%(b-1) = x%(b-1) := by
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod, Int.ofNat_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show (z : Int)-x = Chart.phase a ⟨t, ↑z⟩ - Chart.phase a ⟨t, ↑x⟩ by
    simp only [Chart.phase]; omega, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  unfold Chart.Normal at hz hx
  exact hz.trans hx.symm

private theorem last_admissible (hz : Chart.Normal b a ⟨t, ↑z⟩ p)
    (hx : Chart.Normal b a ⟨t, ↑x⟩ p) (close : z < x+(b-1)) : z ≤ x := by
  have mod := same_class hz hx
  have l := Nat.mod_add_div x (b-1)
  have r := Nat.mod_add_div z (b-1)
  by_cases small : z/(b-1) ≤ x/(b-1)
  · have := Nat.mul_le_mul_left (b-1) small
    omega
  have := Nat.mul_le_mul_left (b-1) (by omega : x/(b-1)+1 ≤ z/(b-1))
  rw [Nat.mul_succ] at this
  omega

private theorem Envelope.residue (env : Envelope b limit F) (hb : 2 ≤ b) (hx : x < limit) :
    ((b-1 : Nat) : Int) ∣ (F x : Int) - 2*x := by
  obtain ⟨y, _, hm, eq⟩ := env.attained hx
  have mod : F x % (b-1) = (x+x) % (b-1) := by
    rw [← eq, Nat.add_mod, digits_mod hb, hm, ← Nat.add_mod]
  apply Int.dvd_of_emod_eq_zero
  rw [show (2 : Int)*x = ↑(x+x) by omega, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.ofNat_emod, ← Int.ofNat_emod, mod]

theorem advance_spec (hb : 2 ≤ b) (hH : b-1 ≤ H) (env : Envelope b limit F) (ht : t < b^4)
    (hx : x < limit) (norm : Chart.Normal b a ⟨t, ↑x⟩ p) :
    let z := advanceAt b H a F t x
    H < z + (b-1) ∧ Chart.Normal b a ⟨t+1, ↑z⟩ p ∧
    ∀ u ≤ x, Chart.Normal b a ⟨t, ↑u⟩ p → Chart.positive b a t u ≤ ↑z := by
  let z := advanceAt b H a F t x
  have step : F x + a.toNat ≤ z + (sum4 b t + (-a).toNat) ∧
      H < z + (b-1) ∧ ((b-1 : Nat) : Int) ∣
        (z : Int)+↑(sum4 b t + (-a).toNat)-↑(F x + a.toNat) :=
    clip_spec (by omega) hH
  rw [sum4_eq hb ht] at step
  refine ⟨step.2.1, ?_, ?_⟩
  · have hd : ((b-1 : Nat) : Int) ∣ (digits b t : Int)-t := by
      apply Int.dvd_of_emod_eq_zero
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, digits_mod hb]
    have diff := Int.dvd_sub (Int.dvd_add step.2.2 (env.residue hb hx)) hd
    have mod : Chart.phase a ⟨t+1, ↑z⟩ % ↑(b-1) =
        (2 * Chart.phase a ⟨t, ↑x⟩) % ↑(b-1) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      rw [show Chart.phase a ⟨t+1, ↑z⟩ - 2 * Chart.phase a ⟨t, ↑x⟩ =
          ((z : Int)+↑(digits b t + (-a).toNat)-↑(F x + a.toNat) + ((F x : Int)-2*x)) -
          ((digits b t : Int)-t) by simp only [Chart.phase]; omega]
      exact diff
    change Chart.Normal b a ⟨t+1, ↑z⟩ p
    unfold Chart.Normal at norm ⊢
    rw [mod, Int.mul_emod, norm, ← Int.mul_emod]
    dsimp only
    rw [Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc]
  · intro u hu phase
    have := env.dominates hx hu (same_class phase norm)
    change Chart.positive b a t u ≤ (z : Int)
    rw [Chart.positive]
    omega

/-- A successful loop visits no sentinel and agrees with the unclipped
length-indexed recursion up to its final value. -/
theorem walk_sound {step : Nat → Nat → Nat} {y : Nat → Nat}
    (upper : H < limit) (next : ∀ i, y (i+1) = step i (y i))
    (pass : walk limit step len t (y t) ≤ H) :
    y (t+len) ≤ H ∧ ∀ i, t ≤ i → i < t+len → y i < limit := by
  induction len generalizing t with
  | zero => exact ⟨pass, fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [walk] at pass
    split at pass
    · rename_i here
      rw [← next] at pass
      obtain ⟨last, rest⟩ := ih pass
      rw [show t+n.succ = t+1+n by omega]
      refine ⟨last, ?_⟩
      intro i hl hr
      by_cases atStart : i = t
      · rwa [atStart]
      exact rest i (by omega) hr
    omega

/-- All five finite-word properties follow from the single terminal
test. The same evaluator can be used for shorter reference words. -/
theorem evaluateAt_sound {exit : Nat} (hb : 2 ≤ b) (hH : b-1 ≤ H) (hV : H ≤ V)
    (upper : exit < limit) (length : len ≤ b^4) (env : Envelope b limit F)
    (ok : evaluateAt b H V a p limit F len ≤ exit) :
    ∃ y : Nat → Nat,
      (∀ z ≤ V, Chart.Normal b a ⟨0, ↑z⟩ p → z ≤ y 0) ∧
      (∀ t ≤ len, ∀ z ≤ H, Chart.Normal b a ⟨t, ↑z⟩ p → z ≤ y t) ∧
      (∀ t < len, ∀ z ≤ y t, Chart.Normal b a ⟨t, ↑z⟩ p →
        Chart.positive b a t z ≤ ↑(y (t+1))) ∧
      (∀ t < len, y t < limit) ∧ y len ≤ exit := by
  let y : Nat → Nat := Nat.rec (firstAt b V a p) (fun t z => advanceAt b H a F t z)
  have next (t : Nat) : y (t+1) = advanceAt b H a F t (y t) := rfl
  obtain ⟨endpt, small⟩ := walk_sound (len := len) (t := 0) upper next ok
  rw [Nat.zero_add] at endpt small
  have first : V < y 0 + (b-1) ∧ Chart.Normal b a ⟨0, Int.ofNat (y 0)⟩ p := by
    exact first_spec hb (Nat.le_trans hH hV) a p
  have all (t : Nat) (ht : t ≤ len) : H < y t+(b-1) ∧ Chart.Normal b a ⟨t, Int.ofNat (y t)⟩ p := by
    induction t with
    | zero => exact ⟨Nat.lt_of_le_of_lt hV first.1, first.2⟩
    | succ t ih =>
      have now := advance_spec hb hH env (by omega : t < b^4)
        (small t (Nat.zero_le _) ht) (ih (by omega)).2
      exact ⟨now.1, now.2.1⟩
  refine ⟨y, ?_, ?_, ?_, fun t ht => small t (Nat.zero_le _) ht, endpt⟩
  · intro z hz norm
    exact last_admissible norm first.2 (Nat.lt_of_le_of_lt hz first.1)
  · intro t ht z hz norm
    exact last_admissible norm (all t ht).2 (Nat.lt_of_le_of_lt hz (all t ht).1)
  intro t ht
  exact (advance_spec hb hH env (by omega : t < b^4)
    (small t (Nat.zero_le _) ht) (all t (Nat.le_of_lt ht)).2).2.2

end Classification.General.PeakWord

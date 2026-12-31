import Classification.General.BarrierSpeed
import Classification.General.PhysicalEntrance

/-!
The left entrance in EntranceChain §3. Until the first signed hold, the
clock is just elapsed time. After at most two steps the depth reaches
the pivot `(b-l)*b^(h-1)`, above which the local speed theorem applies.
-/
namespace Classification.General

namespace LeftLaunch

variable {b h l u i P H : Nat} {A : Int}

/-- Room for the complement of any initial deficit at the pivot. -/
private theorem deficit_size (hb : 11 ≤ b) (hh : 24 ≤ h) {w : Nat}
    (small : 2*w ≤ 3*((b-1)*h)) :
    w < b^(h-1) ∧ 8*digits b w ≤ (b-1)*h := by
  have hb2 : 2 ≤ b := by omega
  have base : 16*2+32 ≤ b^2 :=
    Nat.le_trans (by decide : 16*2+32 ≤ 11^2) (Nat.pow_le_pow_left hb 2)
  have huge := Reverse.power_affine hb2 (by decide : 0 < 2) base
    (by omega : 2 ≤ h/8-1)
  have bound := Nat.mul_le_mul_left b (by omega : h+h ≤ b^(h/8-1))
  rw [Nat.mul_add, ← Nat.pow_succ', show (h/8-1).succ = h/8 by omega] at bound
  have := Nat.mul_le_mul_right h (Nat.sub_le b 1)
  have hw : w < b^(h/8) := by
    have := Nat.pow_pos (n := h/8) (by omega : 0 < b)
    omega
  refine ⟨Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  have le := Nat.mul_le_mul_left (b-1) (by omega : 8*(h/8) ≤ h)
  rw [Nat.mul_left_comm] at le
  exact Nat.le_trans (Nat.mul_le_mul_left 8 (digits_power_bound hb2 hw)) le

/-- Continue the positive recurrence without resetting. We will only
read this sequence through its first crossing of the width. -/
private def depth (b P u : Nat) (A : Int) : Nat → Int
  | 0 => (P : Int) - 1 - u
  | t+1 => depth b P u A t + digits b (depth b P u A t).toNat + A - digits b t

private theorem repair_step (hb : 11 ≤ b) (hh : 24 ≤ h) (hl : l < b)
    (margin : (Reverse.margin b : Int) ≤ A + ↑(b-l : Nat))
    {t : Nat} (ht : t ≤ 1) (x : Int)
    (below : x < ↑((b-l)*b^(h-1) : Nat))
    (near : 2*↑((b-l)*b^(h-1) : Nat) ≤ 2*x + 3*↑((b-1)*h : Nat) + 2) :
    0 ≤ x ∧ 4*x + 3*↑((b-1)*h : Nat) + 2 ≤
      4*(x + digits b x.toNat + A - digits b t) := by
  have hb2 : 2 ≤ b := by omega
  let w := (↑((b-l)*b^(h-1) : Nat) - 1 - x).toNat
  obtain ⟨low,cost⟩ := deficit_size hb hh (w := w) (by unfold w; omega)
  have wide := Nat.le_mul_of_pos_left (b^(h-1)) (by omega : 0 < b-l)
  have nonneg : 0 ≤ x := by unfold w at low; omega
  have hd := digits_before_boundary hb2 (by omega : 0 < b-l) (h-1) w low
  rw [show (b-l)*b^(h-1)-1-w = x.toNat by unfold w; omega,
    digits_small hb2 (b-l-1) (by omega)] at hd
  have recH : (b-1)*(h-1)+(b-1) = (b-1)*h := by
    rw [← Nat.mul_succ,show (h-1).succ = h by omega]
  have := Nat.mul_le_mul_left (b-1) hh
  rw [digits_small hb2 t (by omega)]
  omega

private theorem split_width (hh : 0 < h) (hl : l < b) :
    (b-l)*b^(h-1) + l*b^(h-1) = b^h := by
  rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hl),
    ← Nat.pow_succ',show (h-1).succ = h by omega]

/-- The first nonnegative excess over the pivot occurs at time at
most two. Every earlier trial depth is a valid positive input. -/
private theorem repair (hb : 11 ≤ b) (hh : 24 ≤ h) (hl : l < b)
    (margin : (Reverse.margin b : Int) ≤ A + ↑(b-l : Nat))
    (entry : 2*u ≤ 2*l*b^(h-1) + 3*((b-1)*h)) :
    ∃ i, i ≤ 2 ∧ ↑((b-l)*b^(h-1) : Nat) ≤ depth b (b^h) u A i ∧
      ∀ t, t < i → 0 ≤ depth b (b^h) u A t ∧ depth b (b^h) u A t < ↑(b^h : Nat) := by
  let K := (b-l)*b^(h-1)
  let x := depth b (b^h) u A
  have split : K + l*b^(h-1) = b^h := split_width (by omega) hl
  have start : x 0 = (↑(b^h : Nat) : Int) - 1 - u := rfl
  rw [Nat.mul_assoc 2 l] at entry
  by_cases h0 : ↑K ≤ x 0
  · exact ⟨0, by decide, h0, fun _ _ => by omega⟩
  obtain ⟨p0,r0⟩ := repair_step hb hh hl margin (by decide : 0 ≤ 1) (x 0)
    (Int.lt_of_not_ge h0) (by change 2*(K : Int) ≤ _; omega)
  change 4*x 0 + _ + 2 ≤ 4*x 1 at r0
  by_cases h1 : ↑K ≤ x 1
  · refine ⟨1, by decide, h1, ?_⟩
    intro t lt
    rw [show t=0 by omega]
    exact ⟨p0,show x 0 < _ by omega⟩
  obtain ⟨p1,r1⟩ := repair_step hb hh hl margin (by decide : 1 ≤ 1) (x 1)
    (Int.lt_of_not_ge h1) (by change 2*(K : Int) ≤ _; omega)
  change 4*x 1 + _ + 2 ≤ 4*x 2 at r1
  refine ⟨2, by decide, show ↑K ≤ x 2 by omega, ?_⟩
  intro t lt
  change 0 ≤ x t ∧ x t < _
  rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl <;> omega

/-- The excess can itself contain a high digit. Its sum with the
leading digit of the pivot is still less than the radix. -/
theorem digits_above (hb : 2 ≤ b) (hl : l < b) {v : Nat} (hv : v < l*b^h) :
    digits b ((b-l)*b^h+v) = b-l + digits b v := by
  have hp : 0 < b^h := Nat.pow_pos (by omega)
  have lt := (Nat.div_lt_iff_lt_mul hp).mpr hv
  have square : v / b^h * b^h + v % b^h = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have one := digits_prefix hb (v/b^h) h _ (Nat.mod_lt v hp)
  have two := digits_prefix hb (b-l+v/b^h) h _ (Nat.mod_lt v hp)
  rw [square, digits_small hb (v/b^h) (by omega)] at one
  rw [Nat.add_mul, Nat.add_assoc, square, digits_small hb (b-l+v/b^h) (by omega)] at two
  omega

private theorem crossing (hb : 11 ≤ b) (hh : 24 ≤ h) (hl : 1 ≤ l) (hl' : l < b)
    (margin : (Reverse.margin b : Int) ≤ A + ↑(b-l : Nat))
    (entry : 2*u ≤ 2*l*b^(h-1) + 3*((b-1)*h)) :
    ∃ t, t ≤ l*b^(h-2)+1 ∧ ↑(b^h : Nat) ≤ depth b (b^h) u A t ∧
      ∀ s, s < t → 0 ≤ depth b (b^h) u A s ∧ depth b (b^h) u A s < ↑(b^h : Nat) := by
  let K := (b-l)*b^(h-1)
  let x := depth b (b^h) u A
  let z := fun t => x t - (K : Int)
  obtain ⟨i,hi,above,prior⟩ := repair hb hh hl' margin entry
  have split : K + l*b^(h-1) = b^h := split_width (by omega) hl'
  have start : 0 ≤ z i := by
    change (K : Int) ≤ x i at above
    unfold z
    omega
  have step (t : Nat) (_ : i ≤ t) (_ : t ≤ l*b^(h-1-1))
      (pos : 0 ≤ z t) (low : z t < ↑(l*b^(h-1) : Nat)) :
      z t + digits b (z t).toNat + Reverse.margin b - digits b t ≤ z (t+1) := by
    have hd := digits_above (by omega : 2 ≤ b) hl'
      (by omega : (z t).toNat < l*b^(h-1))
    have eq : K + (z t).toNat = (x t).toNat := by unfold z at *; omega
    change digits b (K+_) = _ at hd
    rw [eq] at hd
    have recX : x (t+1) = x t + digits b (x t).toNat + A - digits b t := by
      unfold x
      rw [depth]
    unfold z at *
    omega
  obtain ⟨t,first,time,high,prev⟩ :=
    Barrier.speed hb (Nat.le_refl (Reverse.margin b)) hl hl'
      (by omega : 6 ≤ h-1) hi start step
  refine ⟨t,time,?_,?_⟩
  · change _ ≤ x t
    unfold z at high
    omega
  intro s hs
  by_cases lt : s < i
  · exact prior s lt
  obtain ⟨p,q⟩ := prev s (by omega) hs
  unfold z at p q
  change 0 ≤ x s ∧ x s < _
  omega

open Chart

/-- A hold at signed clock `i`, with all earlier inputs on the
nonnegative side of the chart and no intervening reset. -/
structure FirstHold (b P H u : Nat) (A : Int) (i : Nat) : Prop where
  valid : ∀ t, t ≤ i → Valid P (run b P H A (enter P u) t)
  positive : ∀ t, t ≤ i → 0 ≤ (run b P H A (enter P u) t).depth
  clock : ∀ t, t ≤ i → (run b P H A (enter P u) t).clock = t
  earlier : ∀ t, t < i → ¬ Holds b P H A (run b P H A (enter P u) t)
  hit : Holds b P H A (run b P H A (enter P u) i)

private theorem first_of_crossing (hi : i < P)
    (high : (P : Int) ≤ depth b P u A (i+1))
    (prev : ∀ s, s ≤ i → 0 ≤ depth b P u A s ∧ depth b P u A s < (P : Int)) :
    FirstHold b P H u A i := by
  let x := depth b P u A
  have out (t : Nat) (ht : t ≤ i) :
      raw b H A ⟨t,x t⟩ = x (t+1) := by
    change (if 0 ≤ x t then positive b A t (x t).toNat else _) = _
    rw [if_pos (prev t ht).1, positive, Int.toNat_of_nonneg (prev t ht).1]
    unfold x
    rw [depth]
  have actual (t : Nat) (ht : t ≤ i) :
      run b P H A (enter P u) t = ⟨t,x t⟩ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      have free : ¬ Holds b P H A ⟨t,x t⟩ := by
        rw [Holds,out t ht']
        exact Int.not_le.mpr (prev (t+1) ht).2
      rw [run, ih ht', ordinary free, out t ht']
  constructor
  · intro t ht
    rw [actual t ht]
    have pos : 0 ≤ x t := (prev t ht).1
    refine ⟨Int.le_trans (by omega : -(P : Int) ≤ 0) pos, (prev t ht).2, ?_⟩
    simp only [cell, if_pos pos]
    omega
  · intro t ht
    rw [actual t ht]
    exact (prev t ht).1
  · intro t ht
    rw [actual t ht]
  · intro t ht
    rw [actual t (Nat.le_of_lt ht), Holds, out t (Nat.le_of_lt ht)]
    exact Int.not_le.mpr (prev (t+1) ht).2
  · rw [actual i (Nat.le_refl _), Holds, out i (Nat.le_refl _)]
    exact high

/-- The input clock of the first hold lies strictly before `b^(h-1)`.
The bound uses the actual left width `l` of this entrance. -/
theorem first_hold (hb : 11 ≤ b) (hh : 24 ≤ h) (hl : 1 ≤ l) (hl' : l < b)
    (margin : (Reverse.margin b : Int) ≤ A + ↑(b-l : Nat))
    (entry : 2*u ≤ 2*l*b^(h-1) + 3*((b-1)*h)) :
    ∃ i, i ≤ l*b^(h-2) ∧ i < b^(h-1) ∧ FirstHold b (b^h) ((b-1)*h) u A i := by
  obtain ⟨t,time,high,prev⟩ := crossing hb hh hl hl' margin entry
  have ht : t ≠ 0 := by
    intro ez
    rw [ez,depth] at high
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht
  have lt := Nat.mul_lt_mul_of_pos_right hl' (Nat.pow_pos (n := h-2) (by omega : 0 < b))
  rw [← Nat.pow_succ', show (h-2).succ = h-1 by omega] at lt
  have := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le h 1)
  exact ⟨i,by omega,by omega,first_of_crossing (by omega) high
    (fun t ht => prev t (by omega))⟩

/-- At the last block's narrow left entrance the pivot is the
target itself. The two repair steps put the first hold at clock
zero or one, so the ordinary early condition can be reused directly. -/
theorem narrow_hold (hb : 11 ≤ b) (hh : 24 ≤ h)
    (margin : (Reverse.margin b : Int) ≤ A + ↑(b-1 : Nat))
    (entry : 2*u ≤ 3*((b-1)*h)) :
    ∃ i, i ≤ 1 ∧ FirstHold b (b^h) ((b-1)*h) u A i := by
  obtain ⟨n,time,high,prev⟩ := repair (A := A) (u := u) hb hh (by omega : 0 < b)
    (by omega) (by simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add] using entry)
  have pivot : (b-0)*b^(h-1) = b^h := by
    rw [Nat.sub_zero, ← Nat.pow_succ', show (h-1).succ = h by omega]
  rw [pivot] at high
  have nz : n ≠ 0 := by
    intro eq
    rw [eq,depth] at high
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero nz
  have size := pow_grows (by omega : 2 ≤ b) h
  exact ⟨i,by omega,first_of_crossing (by omega) high (fun t ht => prev t (by omega))⟩

end LeftLaunch

/-- Direct reconstruction when the signed input states are known
to be valid, including the last transition out of the segment. -/
theorem Chart.trace_of_valid_inputs {b h P H d e B x u n : Nat} {A : Int} {s : Chart.State}
    (S : Chart b h P H d A) (rule : Chart.LocalRule b e P d B)
    (start : term b e x u = B + Chart.position P s)
    (valid : ∀ i, i < n → Chart.Valid P (Chart.run b P H A s i)) :
    Chart.Trace b e P H B x u n A s := by
  refine ⟨valid,?_⟩
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    have hs := valid i hi
    rw [Nat.add_succ, term, ih (by omega), rule _ hs.in_block, Chart.run,
      S.step_position hs.lower hs.upper]

namespace Physical

open FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {d0 e h Y x k j t u l : Nat}

/-- A mark on the original orbit at the first signed hold, retaining
the input clock estimate. In particular this mark precedes the cut. -/
theorem left_mark_early (hb : 11 ≤ r.b) (hh : 24 ≤ h)
    (edge : BridgeBoundary r.b e d0 h Y D.C)
    (hj : 2 ≤ j) (hj' : j < r.b) (E : FirstEntry r.b e h Y x j D.C t u)
    (hl : 1 ≤ l) (hl' : l < r.b)
    (margin : (Reverse.margin r.b : Int) ≤ D.C + j + ↑(r.b-l : Nat))
    (entry : 2*u ≤ 2*l*r.b^(h-1) + 3*((r.b-1)*h)) :
    ∃ i, i ≤ l*r.b^(h-2) ∧ i < r.b^(h-1) ∧
      (stateAt r.b h D.C j u i).clock = i ∧
      BlockMark r.b e h Y x D.C j (t+1+i) ∧ ¬ AfterCut r D e h Y x j (t+1+i) := by
  obtain ⟨i,time,early,first⟩ := LeftLaunch.first_hold hb hh hl hl' margin entry
  obtain ⟨d,S,rule⟩ := edge.chart (by omega) hj'
  have tr := S.trace_of_valid_inputs (s := Chart.enter (r.b^h) u)
    (x := x) (u := t+1) (n := i+1) rule (by rw [Chart.position_enter,E.hit])
    (fun v hv => first.valid v (by omega))
  have clock : (stateAt r.b h D.C j u i).clock = i := first.clock i (Nat.le_refl _)
  refine ⟨i,time,early,clock,(E.mark_iff hj' tr (Nat.lt_succ_self i)).mpr first.hit,?_⟩
  intro cut
  have late := cut t u E
  rw [Nat.add_sub_cancel_left, clock] at late
  have beta_pos : 0 < beta j := by unfold beta; split <;> omega
  have := Nat.le_mul_of_pos_left (r.b^(h-1)) beta_pos
  omega

/-- The left field of `Exits` follows uniformly from the finite
width and margin conditions for each incoming group. -/
theorem exits_left (hr : r ∈ Obstruction.rows) (hh : 24 ≤ h)
    (edge : BridgeBoundary r.b e d0 h Y D.C)
    (widths : ∀ j, 2 ≤ j → j < r.J → ∀ g < r.groups,
      1 ≤ F.left j g ∧ F.left j g < r.b ∧
      (Reverse.margin r.b : Int) ≤ D.C + j + ↑(r.b-F.left j g : Nat)) :
    ∀ j, 2 ≤ j → j < r.J → ∀ t u, FirstEntry r.b e h Y x j D.C t u →
      F.leftSide h k j t u →
      ∃ s, BlockMark r.b e h Y x D.C j s ∧ ¬ AfterCut r D e h Y x j s := by
  intro j hj hj' t u E entry
  have g : arrival r k t < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  obtain ⟨hl,hl',margin⟩ := widths j hj hj' _ g
  have := row_preceding hr
  obtain ⟨i,_,_,_,mark,early⟩ := left_mark_early (Obstruction.row_radix hr).1 hh edge
    hj (by omega) E hl hl' margin entry
  exact ⟨t+1+i,mark,early⟩

end Physical
end Classification.General

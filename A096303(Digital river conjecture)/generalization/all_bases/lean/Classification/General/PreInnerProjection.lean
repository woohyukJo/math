import Classification.General.PreInnerCaps
import Classification.General.NegativeFloor

/-!
The bounded first-hit window descends one order at a time. A sufficiently
deep fixed subdivision allows the unconditional negative-floor theorem to
replace any explicit numerical cutoff for negative coefficients.
-/
namespace Classification.General.PreInner

open Matched Projection

variable {b k h ℓ i lo hi s t T W I Y J C : Nat} {x : Nat → Nat} {A a p : Int}

/-- A one-step projection across the last matched clock and state cells.
The lead and overshoot are both preserved. -/
theorem descend (hb : 2 ≤ b) (prev : Window b (h+1) T W A)
    (jump : (b-1)*(h+2)+A.toNat ≤ (h+1)*(h+1))
    (room : (h+1)*(h+1) < b^(h+1))
    (top : BeforeTop b A (b^(h+2)) lo hi x)
    (stable : StableNonzero b p) (hp : PortionPhase b A lo hi x p)
    (hit : b^(h+2) ≤ x hi) (clock : hi < b^(h+1))
    (cut : pivot b h < hi) (active : lo ≤ hi)
    (small : x (max lo (pivot b h)) ≤ pivot b (h+1)+(h+1)*(h+1)) :
    b^(h+1)-hi ≤ T ∧ x hi ≤ b^(h+2)+W := by
  have time := width hb h
  have space : pivot b (h+1) + b^(h+1) = b^(h+2) := width hb (h+1)
  obtain ⟨u,hu,hu',start,above⟩ := top.excess_start hb (Nat.le_max_left _ _)
    (by omega : max lo (pivot b h) ≤ hi) (Nat.le_refl _) small jump (by omega)
  have lt : u < hi := by
    by_cases e : u = hi
    · subst u
      omega
    omega
  have td : b^h ∣ pivot b h := Nat.dvd_mul_left _ _
  have yd : b^(h+1) ∣ pivot b (h+1) := Nat.dvd_mul_left _ _
  have cost : coefficient b A (pivot b h) (pivot b (h+1)) = A := by
    rw [coefficient, pivot, pivot, digits_shift hb, digits_shift hb]
    omega
  have prior (j : Nat) (hj : u ≤ j) (hj' : j < hi) : x j < pivot b (h+1)+b^(h+1) := by
    rw [space]
    exact top.below j (by omega) hj'
  obtain ⟨seg,phase⟩ := drop_top hb (top.portion.restrict (by omega : lo ≤ u) (Nat.le_refl _))
    td yd (by omega) (by omega) hu' (Nat.le_refl _) above prior
    (hp u (by omega) hu') cost
  have e : drop (pivot b h) (pivot b (h+1)) x (u-pivot b h) ≤ (h+1)*(h+1) := by
    rw [drop_eval _ _ (by omega : pivot b h ≤ u)]
    omega
  have hhit : b^(h+1) ≤ drop (pivot b h) (pivot b (h+1)) x (hi-pivot b h) := by
    rw [drop_eval _ _ (by omega : pivot b h ≤ hi)]
    omega
  have hprev : hi-pivot b h < b^(h+1-1) := by rw [Nat.add_sub_cancel]; omega
  obtain ⟨lead,over⟩ := prev (by omega) hprev e seg (stable.advance _) phase hhit
  rw [Nat.add_sub_cancel] at lead
  rw [drop_eval _ _ (by omega : pivot b h ≤ hi)] at over
  omega

/-- Exact comparisons at sufficiently negative coefficients have a
linear peak from arbitrary entry clocks. -/
def Floor (b : Nat) (a : Int) (C : Nat) : Prop :=
  ∀ {d : Int} {lo hi H : Nat} {x : Nat → Nat}, d ≤ a → lo ≤ hi →
    x lo ≤ H → ExactPortion b d lo hi x → x hi ≤ C*H

theorem exists_floor (hb : 3 ≤ b) : ∃ a C, 0 < C ∧ Floor b a C := by
  obtain ⟨a,C,_,pos,univ⟩ := NegativeFloor.exists_bound hb
  refine ⟨a,C,pos,?_⟩
  intro d lo hi H x hd h init seg
  have steps (i : Nat) (hi' : i < hi-lo) :
      Mass.ComparisonStep b H d (lo+i) (x (lo+i)) (x (lo+(i+1))) := by
    have e := seg (lo+i) (by omega) (by omega)
    rw [Chart.positive] at e
    rw [← Nat.add_assoc]
    exact .inr ⟨_,Nat.le_refl _,by omega⟩
  have := univ d hd H (hi-lo) lo (fun i => x (lo+i)) init steps (hi-lo) (Nat.le_refl _)
  dsimp only at this
  rwa [Nat.add_sub_of_le h] at this

/-- At the penultimate cut any excess lies on a fresh portion inside
the last short interval. Removing that interval's prefixes lowers the
coefficient far enough for the linear peak theorem. -/
theorem Floor.cut (f : Floor b a C) (hb : 2 ≤ b)
    (top : BeforeTop b A (b^(h+2)) lo hi x)
    (clock : T + b^k = pivot b h) (time : b^k ∣ T)
    (cost : coefficient b A T (pivot b (h+1)) ≤ a)
    (late : pivot b h < hi) (entered : lo ≤ pivot b h)
    (init : x lo < pivot b (h+1))
    (prior : ∀ t, lo ≤ t → t ≤ T → x t < pivot b (h+1)) :
    x (pivot b h) ≤ pivot b (h+1)+C*((b-1)*(h+2)+A.toNat) := by
  by_cases low : x (pivot b h) < pivot b (h+1)
  · omega
  obtain ⟨u,hu,hu',start,above⟩ := top.excess_start (Y := pivot b (h+1)) hb
    (Nat.le_refl _) entered (Nat.le_of_lt late) (by omega) (Nat.le_refl _) (by omega)
  have ud : T ≤ u := by
    by_cases old : u ≤ T
    · have := prior u hu old
      have := above u (Nat.le_refl _) hu'
      omega
    omega
  have yd : b^(h+1) ∣ pivot b (h+1) := Nat.dvd_mul_left _ _
  have first : drop T (pivot b (h+1)) x (u-T) ≤ (b-1)*(h+2)+A.toNat := by
    rw [drop_eval _ _ ud]
    omega
  have seg := (top.portion.restrict hu (Nat.le_of_lt late)).shift_prefixes hb time yd
    ud (by omega) above (fun j hj hj' => by
      rw [width hb]
      exact top.below j (by omega) (by omega))
  have := f cost (by omega) first seg
  rw [drop_eval _ _ (by omega : T ≤ pivot b h)] at this
  omega

/-- Cell i is the last one before the penultimate cut. -/
structure Last (b k h i : Nat) (A a : Int) : Prop where
  time : (i+1)*b^k = pivot b h
  space : (i+1)*b^(k+1) = pivot b (h+1)
  cost : coefficient b A (i*b^k) (pivot b (h+1)) ≤ a

theorem last (hb : 2 ≤ b) (hℓ : A+1-↑((b-1)*ℓ) ≤ a) (k : Nat) :
    Last b k (ℓ+k) ((b-1)*b^ℓ-1) A a := by
  have pos := Nat.pow_pos (by omega : 0 < b) (n := ℓ)
  have ge := Nat.le_mul_of_pos_left (b^ℓ) (by omega : 0 < b-1)
  have diff : (b-1)*b^ℓ-1 = (b-2)*b^ℓ+(b^ℓ-1) := by
    have e : (b-2)*b^ℓ+b^ℓ = (b-1)*b^ℓ := by
      rw [← Nat.succ_mul, show (b-2).succ = b-1 by omega]
    omega
  have pay := digits_complement hb ℓ 0 pos
  rw [Nat.sub_zero,digits_zero,Nat.add_zero] at pay
  constructor
  · rw [Nat.sub_add_cancel (by omega), Nat.mul_assoc, ← Nat.pow_add, pivot]
  · rw [Nat.sub_add_cancel (by omega), Nat.mul_assoc, ← Nat.pow_add,
      ← Nat.add_assoc, pivot]
  · rw [coefficient, pivot, digits_shift hb, digits_shift hb, diff,
      digits_prefix hb _ _ _ (by omega), pay, digits_small hb _ (by omega),
      digits_small hb _ (by omega)]
    omega

theorem Last.window (E : Last b k h i A a) (hb : 2 ≤ b)
    (caps : Caps b k s J A) (f : Floor b a C) (pos : 0 < C)
    (lower : b^k ≤ J) (upper : J < b^(k+1))
    (fit : (h+2)*(h+2) < b^k) (hk : k ≤ h)
    (margin : C*((b-1)*(h+2)+A.toNat) ≤ k*k) (prev : Window b (h+1) T W A) :
    Window b (h+2) T W A := by
  intro lo hi x p lt clock init top stable phase hit
  change hi < b^(h+1) at clock
  change b^(h+1)-hi ≤ T ∧ x hi ≤ b^(h+2)+W
  have k1 := Nat.mul_le_mul (by omega : k ≤ h+1) (by omega : k ≤ h+1)
  have k2 := Nat.mul_le_mul (by omega : h+1 ≤ h+2) (by omega : h+1 ≤ h+2)
  have room := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ h+1)
  have cost := Nat.le_mul_of_pos_left ((b-1)*(h+2)+A.toNat) pos
  have grid := fun i t h h' d => caps.grid hb top stable phase (by omega)
    (by omega) upper (by omega) i (t := t) h h' d
  have endpt : pivot b (h+1)+b^(h+1) = b^(h+2) := width hb (h+1)
  have high := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k+1 ≤ h+1)
  have late : pivot b h < hi := by
    apply Nat.lt_of_not_ge
    intro he
    have g := grid (i+1) hi (Nat.le_of_lt lt) (Nat.le_refl _) (by rw [E.time]; exact he)
    rw [E.space] at g
    omega
  have space := E.space
  have time := E.time
  rw [Nat.succ_mul] at time space
  have low : x lo < pivot b (h+1) := by omega
  apply descend hb prev (by omega) (by omega) top stable phase hit clock late (by omega)
  by_cases entr : lo ≤ pivot b h
  · rw [Nat.max_eq_right entr]
    have prior (t : Nat) (h' : lo ≤ t) (u : t ≤ i*b^k) : x t < pivot b (h+1) := by
      have := grid i t h' (by omega) u
      omega
    have := f.cut hb top time (Nat.dvd_mul_left _ _) E.cost late entr low prior
    omega
  rw [Nat.max_eq_left (by omega : pivot b h ≤ lo)]
  omega

theorem base_window (hb : 2 ≤ b) (n : Nat) (A : Int) :
    Window b n (b^(n-1)) ((b-1)*n+A.toNat) A := by
  intro lo hi x p lt _ _ top _ _ _
  have g := top.portion.growth hb (by omega : lo ≤ hi-1) (by omega)
    (top.below _ (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at g
  have := top.below (hi-1) (by omega) (by omega)
  omega

private theorem sizes (hb : 2 ≤ b) (ℓ C : Nat) (A : Int) :
    ∃ J, ∀ k ≥ J, (ℓ+k+2)*(ℓ+k+2) < b^k ∧
      C*((b-1)*(ℓ+k+2)+A.toNat) ≤ k*k := by
  obtain ⟨M,large⟩ := affine_pow hb 2 (ℓ+3)
  let e := (b-1)*(ℓ+2)+A.toNat
  refine ⟨M+M+C*(b-1)+C*e+1, ?_⟩
  intro k hk
  have left : ℓ+k+2 < b^(k/2) := by have := large (k/2) (by omega); omega
  have right : ℓ+k+2 < b^(k-k/2) := by have := large (k-k/2) (by omega); omega
  have big := Nat.mul_lt_mul_of_lt_of_lt left right
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : k/2 ≤ k)] at big
  have eq : (b-1)*(ℓ+k+2)+A.toNat = (b-1)*k+e := by
    unfold e
    rw [show ℓ+k+2 = k+(ℓ+2) by omega, Nat.mul_add]
    omega
  refine ⟨big,?_⟩
  rw [eq, Nat.mul_add, ← Nat.mul_assoc]
  have bound := Nat.mul_le_mul_right k (by omega : C*(b-1)+1 ≤ k)
  rw [Nat.succ_mul] at bound
  omega

/-- Only the early and late coarse exclusions are needed. The depth
of the last short interval is chosen after the negative cutoff. -/
theorem Coarse.window (caps : Coarse b A) (hb : 3 ≤ b) :
    ∃ T W N, ∀ n ≥ N, Window b n T W A := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨a,C,pos,f⟩ := exists_floor hb
  let ℓ := A.natAbs+a.natAbs+1
  have hℓ : A+1-↑((b-1)*ℓ) ≤ a := by
    have := Nat.le_mul_of_pos_left ℓ (by omega : 0 < b-1)
    unfold ℓ at *
    omega
  obtain ⟨L,hL⟩ := caps
  obtain ⟨M,hM⟩ := sizes hb' ℓ C A
  let J := L+M
  let N := ℓ+J+1
  refine ⟨b^(N-1), (b-1)*N+A.toNat, N, ?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.le.dest hn
  clear hn
  induction r with
  | zero => exact base_window hb' _ _
  | succ r ih =>
    let k := J+r
    have hl : L ≤ k := by unfold k J; omega
    have hm : M ≤ k := by unfold k J; omega
    obtain ⟨s,F,hF,hF',cap⟩ := hL k hl
    obtain ⟨small,margin⟩ := hM k hm
    rw [show N+r.succ = ℓ+k+2 by unfold N k; omega]
    rw [show N+r = ℓ+k+1 by unfold N k; omega] at ih
    intro lo hi x p hlt
    exact (last hb' hℓ k).window hb' cap f pos hF hF' small (by omega) margin ih hlt

/-- The physical cell follows from the two coarse estimates and the
signed delay comparison. The output window is chosen independently of
the initial denominator K. -/
theorem Coarse.local_exit {m α K : Nat} (caps : Coarse b A)
    (hb : 3 ≤ b) (fac : b-1 = 2^α*m) (hm : m%2=1) (hK : 6*b ≤ K)
    (early : ∃ N, ∀ n ≥ N, Prompt b n K A) :
    ∃ T W, LocalExitLaw b m T W K A := by
  obtain ⟨T,W,N,upper⟩ := caps.window hb
  exact ⟨T,W,PreInner.local_exit hb fac hm hK early ⟨N,upper⟩⟩

end Classification.General.PreInner

import Classification.General.PreInnerGeometry
import Classification.General.FastHeights
import Classification.General.ShiftedPortion

/-!
Local fast exit in FastPlacement §2. The lower estimate concerns signed,
delayed inputs, whereas the upper estimate only concerns ordinary exact
portions starting at polynomial height. Both use a stable nonzero phase.
-/
namespace Classification.General.PreInner

/-- The final tentative output is unconstrained. -/
structure Run (b n lo hi : Nat) (A : Int) (x : Nat → Int) : Prop where
  below : ∀ t, lo ≤ t → t < hi → x t < ↑(b^n : Nat)
  step : ∀ t, lo ≤ t → t < hi →
    x (t+1) = Chart.raw b ((b-1)*n) A ⟨t, x t⟩

/-- There is no delayed signed trajectory missing the target up to and
including clock Q-1. The negative-depth bound is available throughout. -/
def Prompt (b n K : Nat) (A : Int) : Prop :=
  ∀ {lo : Nat} {x : Nat → Int} {p : Int}, lo ≤ 10*(b^n/K) →
    Projection.StableNonzero b p → Run b n lo (b^(n-1)) A x →
    (∀ t, lo ≤ t → t < b^(n-1) → -↑(10*(b^n/K)) ≤ x t) →
    (∀ t, lo ≤ t → t < b^(n-1) → Chart.Normal b A ⟨t, x t⟩ p) → False

/-- Only the first hit of an ordinary nonnegative comparison matters.
The clock on entry can be arbitrary below Q. -/
def Window (b n T W : Nat) (A : Int) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    lo < hi → hi < b^(n-1) → x lo ≤ n*n →
    BeforeTop b A (b^n) lo hi x → Projection.StableNonzero b p →
    PortionPhase b A lo hi x p → b^n ≤ x hi →
    b^(n-1)-hi ≤ T ∧ x hi ≤ b^n + W

variable {b m α n c T W K lo hi t : Nat} {A p : Int} {x : Nat → Int}

theorem Run.growth (R : Run b n lo hi A x) (hb : 2 ≤ b)
    (hl : lo ≤ t) (hu : t < hi) :
    (x (t+1)).toNat ≤ (x t).toNat + ((b-1)*n+A.toNat) := by
  have hs := R.below t hl hu
  have hd := digits_power_bound hb (show (x t).toNat < b^n by
    have := Nat.pow_pos (by omega : 0 < b) (n := n)
    omega)
  rw [R.step t hl hu, Chart.raw]
  simp only [Chart.positive, Chart.negative]
  split <;> omega

theorem Run.initial (R : Run b n lo hi A x) (hb : 2 ≤ b) (start : x lo < 0)
    (hl : lo ≤ t) (hu : t ≤ hi) :
    (x t).toNat ≤ (t-lo)*((b-1)*n+A.toNat) := by
  obtain ⟨i,rfl⟩ := Nat.le.dest hl
  clear hl
  rw [Nat.add_sub_cancel_left]
  induction i with
  | zero => simp only [Nat.add_zero, Nat.zero_mul]; omega
  | succ i ih =>
    have prev := ih (by omega)
    have next := R.growth hb (Nat.le_add_right _ i) hu
    rw [Nat.succ_mul, show lo+i.succ = lo+i+1 by omega]
    omega

theorem Run.last (R : Run b n lo hi A x) {s : Nat}
    (hl : lo ≤ s) (hs : s ≤ hi) (endpt : 0 ≤ x hi) :
    ∃ u, s ≤ u ∧ u ≤ hi ∧
      (x u).toNat ≤ (x s).toNat + ((b-1)*n+A.toNat) ∧
      ∀ t, u ≤ t → t ≤ hi → 0 ≤ x t := by
  induction hi with
  | zero =>
    have h : s = 0 := by omega
    subst s
    refine ⟨0, by omega, by omega, by omega, ?_⟩
    intro t _ ht
    rwa [show t = 0 by omega]
  | succ i ih =>
    by_cases h : s = i+1
    · subst s
      refine ⟨i+1, by omega, by omega, by omega, ?_⟩
      intro t ht ht'
      rwa [show t = i+1 by omega]
    by_cases neg : x i < 0
    · have eq := R.step i (by omega) (by omega)
      rw [Chart.raw, if_neg (by simpa using neg)] at eq
      simp only [Chart.negative] at eq
      refine ⟨i+1, hs, Nat.le_refl _, by omega, ?_⟩
      intro t ht ht'
      rwa [show t = i+1 by omega]
    have seg : Run b n lo i A x :=
      ⟨fun t ht ht' => R.below t ht (by omega), fun t ht ht' => R.step t ht (by omega)⟩
    obtain ⟨u,hu,hu',small,above⟩ := ih seg (by omega) (by omega)
    refine ⟨u,hu, by omega, small, ?_⟩
    intro t ht ht'
    by_cases he : t = i+1
    · rwa [he]
    exact above t ht (by omega)

theorem Run.bounds (R : Run b n lo hi A x) (hb : 2 ≤ b)
    (hle : lo ≤ hi) (start : x lo < 0) (hit : ↑(b^n : Nat) ≤ x hi)
    (early : hi < b^(n-1)) (room : n*n < b^n)
    (budget : (α+1)*((b-1)*n + A.toNat) ≤ n*n)
    (stable : Projection.StableNonzero b p)
    (phase : ∀ t, lo+α ≤ t → t < hi → Chart.Normal b A ⟨t,x t⟩ p)
    (upper : Window b n T W A) :
    b^(n-1)-hi ≤ T ∧ (x hi).toNat ≤ b^n+W := by
  have later : lo+α < hi := by
    apply Classical.byContradiction
    intro h
    have hg := R.initial hb start hle (Nat.le_refl _)
    have := Nat.mul_le_mul_right ((b-1)*n + A.toNat) (show hi-lo ≤ α+1 by omega)
    omega
  obtain ⟨u,hu,hu',small,above⟩ := R.last (Nat.le_add_right lo α) (by omega) (by omega)
  have start' : (x u).toNat ≤ n*n := by
    have h := R.initial hb start (Nat.le_add_right lo α) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    rw [Nat.succ_mul] at budget
    omega
  have lt : u < hi := by
    by_cases he : u = hi
    · subst u
      omega
    omega
  let y := fun t => (x t).toNat
  have top : BeforeTop b A (b^n) u hi y := by
    constructor
    · intro t ht ht'
      have h := above t ht (by omega)
      have h' := above (t+1) (by omega) (by omega)
      have e := R.step t (by omega) ht'
      rw [Chart.raw, if_pos h] at e
      exact (Int.toNat_of_nonneg h').trans e
    · intro t ht ht'
      have h := above t ht (by omega)
      have := R.below t (by omega) ht'
      unfold y
      omega
  have norm : Chart.Normal b A ⟨u,↑(y u)⟩ p := by
    rw [show (y u : Int) = x u from Int.toNat_of_nonneg (above _ (Nat.le_refl _) hu')]
    exact phase _ hu lt
  exact upper lt early start' top stable (top.portion.phase hb norm) (by unfold y; omega)

/-- Simultaneous size estimates at one order. -/
structure Room (b α n K W : Nat) (A : Int) : Prop where
  transient : α ≤ b^n/K
  narrow : 5*(b^n/K) < b^(n-1)
  clock : b^(n-1) < b^n
  safe : 5*(b^n/K)+5*(b^n/K) ≤ b^n
  cost : (↑((b-1)*n) : Int)-A ≤ ↑(5*(b^n/K))
  reverse : Reverse.Bounded b (-A) (5*(b^n/K)) (5*(b^n/K)+5*(b^n/K))
  small : n*n < b^n
  budget : (α+1)*((b-1)*n+A.toNat) ≤ n*n
  tail : W < b^n

theorem eventual_room (hb : 3 ≤ b) (hK : 6*b ≤ K) (α W : Nat) (A : Int) :
    ∃ N, ∀ n ≥ N, Room b α n K W A := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨L,hL⟩ := Reverse.affine_tight hb' (-A) (u := 1) (by decide) 0
    (k := 1) (by decide)
  obtain ⟨M,hM⟩ := affine_pow hb' (K*(b-1)) (K*(α+A.natAbs+L))
  obtain ⟨J,hJ⟩ := Projection.square_room hb' A
  refine ⟨J+M+W+A.toNat+(α+1)*b+1, ?_⟩
  intro n hn
  have h : (b-1)*n+(α+A.natAbs+L) ≤ b^n/K := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < K), Nat.mul_comm, Nat.mul_add,
      ← Nat.mul_assoc]
    exact Nat.le_of_lt (hM n (by omega))
  have width : b^n = b*b^(n-1) := by
    rw [← Nat.pow_succ', show (n-1).succ = n by omega]
  have high := Nat.mul_le_mul_right (b^(n-1)) hb
  have pos := Nat.pow_pos (by omega : 0 < b) (n := n-1)
  have cap : 6*(b^n/K) ≤ b^(n-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [← width, ← Nat.mul_assoc, Nat.mul_comm b 6]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hK) (Nat.mul_div_le _ _)
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_,
    (hJ n (by omega)).2.1, ?_, Nat.lt_of_le_of_lt (by omega) (pow_grows hb' n)⟩
  · simp only [Nat.one_mul, Nat.add_zero, Nat.div_one] at hL
    exact hL _ (by omega)
  · have hA : (b-1)*n + A.toNat ≤ b*n := by
      rw [show b*n = (b-1)*n+n by rw [← Nat.succ_mul, show (b-1).succ = b by omega]]
      omega
    have e := Nat.mul_le_mul_left (α+1) hA
    rw [← Nat.mul_assoc (α+1) b] at e
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (by omega))

theorem first {S : Nat} (hl : lo ≤ t) (ht : ↑S ≤ x t) :
    ∃ i, lo ≤ i ∧ i ≤ t ∧ ↑S ≤ x i ∧ ∀ j, lo ≤ j → j < i → x j < ↑S := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : ∃ j, lo ≤ j ∧ j < t ∧ ↑S ≤ x j
    · obtain ⟨j,hj,hj',hit⟩ := h
      obtain ⟨i,hi,hi',e,g⟩ := ih j hj' hj hit
      exact ⟨i,hi,by omega,e,g⟩
    refine ⟨t,hl,Nat.le_refl _,ht,?_⟩
    intro j hj hj'
    exact Int.lt_of_not_ge fun he => h ⟨j,hj,hj',he⟩

variable {z : Nat}

theorem Room.run (r : Room b α n K W A)
    (C : Chart b n (b^n) ((b-1)*n) c A) (h : hi ≤ b^(n-1))
    (start : -1-↑(5*(b^n/K)) ≤ depth b c (b^n) lo z lo)
    (below : ∀ t, lo ≤ t → t < hi → depth b c (b^n) lo z t < ↑(b^n : Nat)) :
    Run b n lo hi A (depth b c (b^n) lo z) ∧
      ∀ t, lo ≤ t → t < hi → -↑(10*(b^n/K)) ≤ depth b c (b^n) lo z t := by
  have ht := r.clock
  have safe := r.safe
  have key (t : Nat) (hl : lo ≤ t) (hu : t < hi) :
      -↑(10*(b^n/K)) ≤ depth b c (b^n) lo z t := by
    have hh := floor C r.cost r.safe r.reverse start (hi := t) (by omega)
      (fun i a d => below i a (by omega)) hl
    omega
  refine ⟨⟨below,?_⟩, key⟩
  intro t hl hu
  have := key t hl hu
  exact update C hl (by omega) (below t hl hu)

theorem Room.hit (r : Room b α n K W A) (C : Chart b n (b^n) ((b-1)*n) c A)
    (early : Prompt b n K A) (upper : Window b n T W A)
    (hl : lo < 5*(b^n/K)) (neg : depth b c (b^n) lo z lo < 0)
    (start : -1-↑(5*(b^n/K)) ≤ depth b c (b^n) lo z lo)
    (stable : Projection.StableNonzero b p)
    (phase : ∀ t ≥ lo+α, depth b c (b^n) lo z t < ↑(b^n : Nat) →
      Chart.Normal b A ⟨t, depth b c (b^n) lo z t⟩ p) :
    ∃ i, lo < i ∧ i < b^(n-1) ∧ ↑(b^n : Nat) ≤ depth b c (b^n) lo z i ∧
      b^(n-1)-i ≤ T ∧ (depth b c (b^n) lo z i).toNat ≤ b^n+W := by
  have someHit : ∃ t, lo ≤ t ∧ t < b^(n-1) ∧ ↑(b^n : Nat) ≤ depth b c (b^n) lo z t := by
    apply Classical.byContradiction
    intro none
    have below (t : Nat) (a : lo ≤ t) (d : t < b^(n-1)) :
        depth b c (b^n) lo z t < ↑(b^n : Nat) :=
      Int.lt_of_not_ge fun he => none ⟨t,a,d,he⟩
    obtain ⟨R,bound⟩ := r.run C (Nat.le_refl _) start below
    have := r.transient
    exact early (lo := lo+α) (by omega) stable
      ⟨fun t a d => below t (by omega) d, fun t a d => R.step t (by omega) d⟩
      (fun t a d => bound t (by omega) d)
      (fun t a d => phase t a (below t (by omega) d))
  obtain ⟨t,a,d,ht⟩ := someHit
  obtain ⟨i,hi,hi',hit,below⟩ := first a ht
  have lt : lo < i := by
    by_cases he : lo = i
    · subst i
      omega
    omega
  obtain ⟨R,_⟩ := r.run C (by omega : i ≤ b^(n-1)) start below
  exact ⟨i,lt,by omega,hit,R.bounds (Nat.le_trans (by decide) C.base) hi neg hit
    (by omega) r.small r.budget stable (fun t a d => phase t a (below t (by omega) d)) upper⟩

theorem Room.fast (r : Room b α n K W A) (C : Chart b n (b^n) ((b-1)*n) c A)
    (fac : b-1 = 2^α*m) (hm : m%2=1)
    (early : Prompt b n K A) (upper : Window b n T W A) :
    FastExit b m n (b^(n-1)) c T W (b^n/K) := by
  intro j y hj hj' hy live
  obtain ⟨lo,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let z := (lo+1)*b^n+y
  have entry : depth b c (b^n) lo z lo = -1-↑y := depth_entry _ _ _ _ _
  obtain ⟨p,stable,normal⟩ := periodic_phase fac hm (x := z+c) live lo
  have phase' (t : Nat) (hl : lo+α ≤ t) (below : depth b c (b^n) lo z t < ↑(b^n : Nat)) :
      Chart.Normal b A ⟨t,depth b c (b^n) lo z t⟩ p :=
    (phase C below).trans (normal t hl)
  obtain ⟨i,hi,hi',hit,tim,ov⟩ := r.hit C early upper (z := z) (by omega : lo < 5*(b^n/K))
    (by omega) (by omega) stable phase'
  let v := (depth b c (b^n) lo z i).toNat - b^n
  have hv : v ≤ W := by unfold v; omega
  refine ⟨b^(n-1)-i, v, i-lo, ⟨by omega,tim,hv⟩, by omega, Nat.lt_of_le_of_lt hv r.tail,
    by omega, ?_⟩
  have split : b^(n-1)*b^n = (b^(n-1)-i)*b^n+i*b^n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  change term b c z (i-lo) = _
  have id : depth b c (b^n) lo z i = ↑((i+1)*b^n) - 1 - ↑(term b c z (i-lo)) := rfl
  rw [Nat.succ_mul] at id
  unfold v
  omega

/-- The signed comparison and the ordinary upper window suffice for the
physical cell at every sufficiently large order. -/
theorem local_exit (hb : 3 ≤ b) (fac : b-1 = 2^α*m) (hm : m%2=1) (hK : 6*b ≤ K)
    (early : ∃ N, ∀ n ≥ N, Prompt b n K A) (upper : ∃ N, ∀ n ≥ N, Window b n T W A) :
    LocalExitLaw b m T W K A := by
  obtain ⟨L,hL⟩ := early
  obtain ⟨M,hM⟩ := upper
  obtain ⟨J,hJ⟩ := eventual_room hb hK α W A
  refine ⟨L+M+J,?_⟩
  intro n hn c hc
  have C : Chart b n (b^n) ((b-1)*n) c A := ⟨hb,rfl,rfl,by omega⟩
  exact (hJ n (by omega)).fast C fac hm (hL n (by omega)) (hM n (by omega))

end Classification.General.PreInner

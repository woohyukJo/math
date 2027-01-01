import Classification.General.PreInner

/-!
The two separate estimates of FastBand §3 are used on exact portions.
The first bounds the time of the first hit. The second controls the
excess on a late portion at the adjusted coefficient. Clock and state
prefixes can have different lengths.
-/
namespace Classification.General.PreInner

open Matched

/-- A local clock cell has length b^k and spatial width b^(k+1).
L is the forbidden initial duration and F is the allowed excess. -/
structure Caps (b k L F : Nat) (A : Int) : Prop where
  first : ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    lo < hi → hi ≤ b^k → x lo ≤ F → BeforeTop b A (b^(k+1)) lo hi x →
    Projection.StableNonzero b p → PortionPhase b A lo hi x p →
    b^(k+1) ≤ x hi → L ≤ hi
  late : ∀ {a : Int} {lo hi : Nat} {x : Nat → Nat} {p : Int},
    a ≤ A+1 → L ≤ lo → lo < hi → hi ≤ b^k → x lo ≤ k*k →
    BeforeTop b a F lo hi x → Projection.StableNonzero b p →
    PortionPhase b a lo hi x p → x hi < F

/-- The excess need only lie between the polynomial error and the
cell width. A fixed positive fraction strictly below one suffices. -/
def Coarse (b : Nat) (A : Int) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, ∃ L F, b^k ≤ F ∧ F < b^(k+1) ∧ Caps b k L F A

variable {b k n L F i lo hi s t T Y U V : Nat} {x : Nat → Nat} {A a p : Int}

theorem drop_top (hb : 2 ≤ b) (step : ExactPortion b A s t x)
    (ht : b^k ∣ T) (hy : b^n ∣ Y) (start : T ≤ s) (stop : t ≤ T+b^k)
    (e : s ≤ t) (size : U ≤ b^n) (above : ∀ j, s ≤ j → j ≤ t → Y ≤ x j)
    (below : ∀ j, s ≤ j → j < t → x j < Y+U)
    (hp : Chart.Normal b A ⟨s,↑(x s)⟩ p) (eq : coefficient b A T Y = a) :
    BeforeTop b a U (s-T) (t-T) (drop T Y x) ∧
    PortionPhase b a (s-T) (t-T) (drop T Y x) ((2 : Int)^T*p) := by
  have seg := step.shift_prefixes hb ht hy start stop above (fun j h h' => by
    have := below j h h'
    omega)
  have norm := normal_drop hb start (above s (Nat.le_refl _) e) hp
  rw [eq] at seg norm
  refine ⟨⟨seg, ?_⟩,seg.phase hb norm⟩
  intro j hj hj'
  have up := below (T+j) (by omega) (by omega)
  have down := above (T+j) (by omega) (by omega)
  unfold drop
  omega

/-- In a cell with matching prefixes, no positive portion can attain
the next pivot before the forbidden duration has elapsed. -/
theorem Caps.arrival (caps : Caps b k L F A) (hb : 2 ≤ b)
    (top : BeforeTop b A (b^n) lo hi x)
    (stable : Projection.StableNonzero b p) (hp : PortionPhase b A lo hi x p)
    (jump : (b-1)*n+A.toNat ≤ F) (size : F < b^(k+1))
    (time : T = i*b^k) (space : Y = i*b^(k+1))
    (init : x (max lo T) ≤ Y+F)
    (hl : max lo T ≤ t) (ht : t ≤ hi) (stop : t ≤ T+b^k)
    (hit : Y+b^(k+1) ≤ x t) : T+L ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases reached : T+L ≤ t
    · exact reached
    obtain ⟨s,hs,hs',start,above⟩ := top.excess_start hb (Nat.le_max_left _ _)
      hl ht init jump (by omega)
    have lt : s < t := by
      by_cases h : s = t
      · subst s
        omega
      omega
    have prior (j : Nat) (hj : s ≤ j) (hj' : j < t) : x j < Y+b^(k+1) := by
      apply Nat.lt_of_not_ge
      intro he
      have := ih j hj' (by omega) (by omega) (by omega) he
      omega
    have td : b^k ∣ T := by rw [time]; exact Nat.dvd_mul_left _ _
    have yd : b^(k+1) ∣ Y := by rw [space]; exact Nat.dvd_mul_left _ _
    have cost : coefficient b A T Y = A := by
      rw [coefficient, time, space, digits_shift hb, digits_shift hb]
      omega
    obtain ⟨seg,phase⟩ := drop_top hb (top.portion.restrict (by omega : lo ≤ s) ht)
      td yd (by omega) stop hs' (Nat.le_refl _) above prior (hp s (by omega) (by omega)) cost
    have e : drop T Y x (s-T) ≤ F := by
      rw [drop_eval _ _ (by omega : T ≤ s)]
      omega
    have h : b^(k+1) ≤ drop T Y x (t-T) := by
      rw [drop_eval _ _ (by omega : T ≤ t)]
      omega
    have := caps.first (by omega) (by omega) e seg (stable.advance T) phase h
    omega

theorem Caps.cell (caps : Caps b k L F A) (hb : 2 ≤ b)
    (top : BeforeTop b A (b^n) lo hi x)
    (stable : Projection.StableNonzero b p) (hp : PortionPhase b A lo hi x p)
    (jump : (b-1)*n+A.toNat ≤ k*k) (tiny : k*k < F) (size : F < b^(k+1))
    (time : T = i*b^k) (space : Y = i*b^(k+1))
    (init : x (max lo T) ≤ Y+F)
    (hl : max lo T ≤ t) (ht : t ≤ hi) (stop : t ≤ T+b^k) :
    x t < Y+b^(k+1)+F := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases low : x t < Y+b^(k+1)+F
    · exact low
    obtain ⟨s,hs,hs',start,above⟩ := top.excess_start (Y := Y+b^(k+1)) hb
      (Nat.le_max_left _ _) hl ht (by omega) jump (by omega)
    have lt : s < t := by
      by_cases e : s = t
      · subst s
        omega
      omega
    have arrival := caps.arrival hb top stable hp (by omega) size time space init hs
      (by omega) (by omega) (above s (Nat.le_refl _) hs')
    have prior (j : Nat) (hj : s ≤ j) (hj' : j < t) : x j < Y+b^(k+1)+F :=
      ih j hj' (by omega) (by omega) (by omega)
    have next : Y+b^(k+1) = (i+1)*b^(k+1) := by rw [space,Nat.succ_mul]
    have td : b^k ∣ T := by rw [time]; exact Nat.dvd_mul_left _ _
    have yd : b^(k+1) ∣ Y+b^(k+1) := by rw [next]; exact Nat.dvd_mul_left _ _
    have cost : coefficient b A T (Y+b^(k+1)) ≤ A+1 := by
      have := Reverse.digits_add_power hb 0 i
      rw [Nat.pow_zero, Nat.add_comm 1] at this
      rw [coefficient, next, time, digits_shift hb, digits_shift hb]
      omega
    obtain ⟨seg,phase⟩ := drop_top hb (top.portion.restrict (by omega : lo ≤ s) ht)
      td yd (by omega) stop hs' (Nat.le_of_lt size) above prior (hp s (by omega) (by omega)) rfl
    have e : drop T (Y+b^(k+1)) x (s-T) ≤ k*k := by
      rw [drop_eval _ _ (by omega : T ≤ s)]
      omega
    have bound := caps.late cost (by omega) (by omega) (by omega) e seg (stable.advance T) phase
    rw [drop_eval _ _ (by omega : T ≤ t)] at bound
    omega

theorem Caps.grid (caps : Caps b k L F A) (hb : 2 ≤ b)
    (top : BeforeTop b A (b^n) lo hi x)
    (stable : Projection.StableNonzero b p) (hp : PortionPhase b A lo hi x p)
    (jump : (b-1)*n+A.toNat ≤ k*k) (tiny : k*k < F) (size : F < b^(k+1))
    (init : x lo ≤ F) (i : Nat) (hl : lo ≤ t) (ht : t ≤ hi) (stop : t ≤ i*b^k) :
    x t ≤ i*b^(k+1)+F := by
  induction i generalizing t with
  | zero =>
    rw [Nat.zero_mul] at stop ⊢
    rw [Nat.zero_add, show t = lo by omega]
    exact init
  | succ i ih =>
    rw [Nat.succ_mul] at stop ⊢
    by_cases e : t ≤ i*b^k
    · have := ih hl ht e
      omega
    have start : x (max lo (i*b^k)) ≤ i*b^(k+1)+F := by
      by_cases h : lo ≤ i*b^k
      · rw [Nat.max_eq_right h]
        exact ih h (by omega) (Nat.le_refl _)
      rw [Nat.max_eq_left (by omega : i*b^k ≤ lo)]
      omega
    exact Nat.le_of_lt (caps.cell hb top stable hp jump tiny size rfl rfl start
      (by omega) ht stop)

end Classification.General.PreInner

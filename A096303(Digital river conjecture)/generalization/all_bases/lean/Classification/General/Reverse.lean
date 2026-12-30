import Classification.General.Layout
import Classification.General.LeftBlock

/-! Uniform reverse estimates at stride one, following AnyStride §1.
The step at clock t sends x(t+1) to x(t). The choice of a lower input
is made independently at each step, so no monotonicity of F is needed. -/
namespace Classification.General.Reverse

def Segment (b : Nat) (a : Int) (H lo hi : Nat) (x : Nat → Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → x t ≤ H ∨
    ∃ y ≤ x (t+1), (x t : Int) + digits b t ≤ (y : Int) + digits b y + a

/-- A strict bound valid for every segment, including segments of length zero. -/
def Bounded (b : Nat) (a : Int) (H B : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → Segment b a H lo hi x → x hi ≤ H → x lo < B

private def Limited (b : Nat) (a : Int) (H N B : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → hi ≤ N →
    Segment b a H lo hi x → x hi ≤ H → x lo < B

/- A full block starts at the top clock N-1 with any input below I.
It may stop at any clock in the block. -/
private def Block (b : Nat) (a : Int) (H N I B : Nat) : Prop :=
  ∀ {lo : Nat} {x : Nat → Nat}, lo ≤ N → Segment b a H lo N x → x N < I → x lo < B

variable {b H B I N lo hi ℓ j : Nat} {a : Int} {x : Nat → Nat}

theorem Segment.of_update
    (h : ∀ t, lo ≤ t → t < hi → ∃ y ≤ x (t+1),
      (x t : Int) ≤ max (H : Int) ((y : Int) + digits b y + a - digits b t)) :
    Segment b a H lo hi x := by
  intro t ht ht'
  obtain ⟨y, hy, hs⟩ := h t ht ht'
  by_cases low : x t ≤ H
  · exact .inl low
  exact .inr ⟨y, hy, by omega⟩

theorem Segment.restrict (h : Segment b a H lo hi x) {l u : Nat}
    (hl : lo ≤ l) (hu : u ≤ hi) : Segment b a H l u x :=
  fun t h1 h2 => h t (Nat.le_trans hl h1) (Nat.lt_of_lt_of_le h2 hu)

theorem Segment.weaken (h : Segment b a H lo hi x) {a' : Int} {H' : Nat}
    (ha : a ≤ a') (hH : H ≤ H') : Segment b a' H' lo hi x := by
  intro t ht ht'
  rcases h t ht ht' with hlow | ⟨y, hy, hs⟩
  · exact .inl (Nat.le_trans hlow hH)
  exact .inr ⟨y, hy, by omega⟩

theorem Bounded.weaken (h : Bounded b a H B) {a' : Int} {H' B' : Nat}
    (ha : a' ≤ a) (hH : H' ≤ H) (hB : B ≤ B') : Bounded b a' H' B' :=
  fun hle seg init =>
    Nat.lt_of_lt_of_le (h hle (seg.weaken ha hH) (Nat.le_trans init hH)) hB

theorem Bounded.at_clock (h : Bounded b a H B) (seg : Segment b a H lo hi x)
    (init : x hi ≤ H) {t : Nat} (hl : lo ≤ t) (hu : t ≤ hi) : x t < B :=
  h hu (seg.restrict hl (Nat.le_refl _)) init

private theorem Block.limited (h : Block b a H N I B) (hH : H < I) :
    Limited b a H N B := by
  intro lo hi x hle hN seg init
  let y := fun u => if u ≤ hi then x u else H
  have hy : Segment b a H lo N y := by
    intro t ht _
    by_cases htime : t < hi
    · rw [show y t = x t from if_pos (by omega), show y (t+1) = x (t+1) from if_pos htime]
      exact seg t ht htime
    left
    unfold y
    split
    · rwa [show t = hi by omega]
    exact Nat.le_refl _
  have start : y N < I := by
    unfold y
    split
    · rw [show N = hi by omega]
      omega
    exact hH
  have done := h (Nat.le_trans hle hN) hy start
  rwa [show y lo = x lo from if_pos hle] at done

/- For the first b^ℓ clocks the complemented low digits make every
step above H decrease by at least one. -/
private theorem initial_descent (hb : 2 ≤ b) (hH : H < b^ℓ) (hle : ℓ ≤ j)
    (cost : (↑((b-1)*ℓ) : Int) + ↑((b-1)*ℓ) + a < ↑((b-1)*j))
    (hB : b^ℓ ≤ B) (rest : Limited b a H (b^j) B) :
    Block b a H (b^j) (b^ℓ) B := by
  intro lo x hlo seg init
  have room := Nat.pow_le_pow_right (by omega : 0 < b) hle
  have early (u : Nat) (hu : u ≤ b^ℓ) (hl : lo ≤ b^j-u) :
      x (b^j-u) ≤ H ∨ x (b^j-u)+u < b^ℓ := by
    induction u with
    | zero => exact .inr init
    | succ u ih =>
      have prev := ih (by omega) (by omega)
      have ht : b^j-(u+1) = b^j-1-u := by omega
      rw [ht] at hl ⊢
      rcases seg _ hl (by omega) with h | ⟨y, hy, hs⟩
      · exact .inl h
      rw [show b^j-1-u+1 = b^j-u by omega] at hy
      have dy := digits_power_bound hb (by omega : y < b^ℓ)
      have du := digits_power_bound hb (by omega : u < b^ℓ)
      have comp := digits_complement hb j u (by omega)
      omega
  by_cases short : b^j-b^ℓ ≤ lo
  · have h := early (b^j-lo) (by omega) (by omega)
    rw [show b^j-(b^j-lo) = lo by omega] at h
    omega
  have h := early (b^ℓ) (Nat.le_refl _) (by omega)
  exact rest (by omega) (by omega : b^j-b^ℓ ≤ b^j)
    (seg.restrict (Nat.le_refl _) (by omega)) (by omega)

/- The intervals with positive leading digit have coefficient at most
a-1. Peel them from the top, leaving the zero-prefix interval for last. -/
private theorem concatenate (hb : 2 ≤ b) (hB : I ≤ B)
    (prev : Block b (a-1) H (b^j) I I) (last : Block b a H (b^j) I B)
    (d : Nat) (hd : d+1 ≤ b) : Block b a H ((d+1)*b^j) I B := by
  induction d with
  | zero => rw [Nat.zero_add, Nat.one_mul]; exact last
  | succ d ih =>
    intro lo x hlo seg init
    let r := (d+1)*b^j
    have top : (d+1+1)*b^j = r + b^j := Nat.succ_mul _ _
    rw [top] at hlo seg init
    have slice (k : Nat) (hk : k ≤ b^j) (hl : lo ≤ r+k) : x (r+k) < I := by
      apply prev (x := fun u => x (r+u)) hk _ init
      intro t ht ht'
      rcases seg (r+t) (by omega) (by omega) with h | ⟨y, hy, hs⟩
      · exact .inl h
      have e : digits b (r+t) = d+1 + digits b t := by
        rw [digits_prefix hb _ j _ ht', digits_small hb (d+1) (by omega)]
      refine .inr ⟨y, hy, ?_⟩
      dsimp only
      omega
    by_cases inside : r ≤ lo
    · have h := slice (lo-r) (by omega) (by omega)
      rw [Nat.add_sub_of_le inside] at h
      exact Nat.lt_of_lt_of_le h hB
    exact ih (by omega) (by omega : lo ≤ r)
      (seg.restrict (Nat.le_refl _) (by omega : r ≤ r+b^j)) (slice 0 (Nat.zero_le _) (by omega))

/- A first crossing estimate for all sufficiently shallow blocks. -/
private theorem limited_small (hb : 2 ≤ b) {p A : Nat} (ha : a ≤ A)
    (cap : H+((b-1)*p+A)*N < b^p) : Limited b a H N (b^p) := by
  intro lo hi x hlo hhi seg init
  let K := (b-1)*p+A
  have room (u : Nat) (hu : u ≤ hi) : H+K*u < b^p :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.le_trans hu hhi)) H) cap
  have bound (u : Nat) (hu : u ≤ hi) (hl : lo ≤ hi-u) : x (hi-u) ≤ H+K*u := by
    induction u with
    | zero => simpa using init
    | succ u ih =>
      have prev := ih (by omega) (by omega)
      have hiu := room u (by omega)
      rw [Nat.mul_succ]
      rcases seg _ hl (by omega) with h | ⟨y, hy, hs⟩
      · omega
      rw [show hi-(u+1)+1 = hi-u by omega] at hy
      have := digits_power_bound hb (by omega : y < b^p)
      unfold K at *
      omega
  have endpt := Nat.lt_of_le_of_lt (bound (hi-lo) (by omega) (by omega)) (room _ (by omega))
  rwa [show hi-(hi-lo) = lo by omega] at endpt

theorem floor_invariant (hb : 2 ≤ b) (hH : H < b^ℓ)
    (ha : a + ↑((b-1)*ℓ) ≤ 0) : Bounded b a H (b^ℓ) := by
  intro lo hi x hlo seg init
  have inside (u : Nat) (hu : u ≤ hi) (hl : lo ≤ hi-u) : x (hi-u) ≤ H := by
    induction u with
    | zero => exact init
    | succ u ih =>
      have prev := ih (by omega) (by omega)
      rcases seg _ hl (by omega) with h | ⟨y, hy, hs⟩
      · exact h
      rw [show hi-(u+1)+1 = hi-u by omega] at hy
      have := digits_power_bound hb (by omega : y < b^ℓ)
      omega
  have endpt := inside (hi-lo) (by omega) (by omega)
  rw [show hi-(hi-lo) = lo by omega] at endpt
  omega

/- Increase the coefficient by one. Large cells have a long initial
descent. Small cells never need to use the coefficient induction. -/
theorem raise_coefficient (hb : 2 ≤ b) {A C : Nat} (ha : a ≤ A) (hc : A < C)
    (room : ∀ n ≥ C, (b-1)*(n+n)+A < b^n)
    (hH : H < b^ℓ) (prev : Bounded b (a-1) H (b^ℓ)) :
    Bounded b a H (b^((ℓ+ℓ+C)+(ℓ+ℓ+C))) := by
  let n := ℓ+ℓ+C
  have hbp : 0 < b := by omega
  have lower := Nat.pow_le_pow_right hbp (by unfold n; omega : ℓ ≤ n)
  have larger := Nat.pow_le_pow_right hbp (by unfold n; omega : ℓ ≤ n+n)
  have shallow (i : Nat) (hi : i ≤ n) : Limited b a H (b^i) (b^(n+n)) := by
    apply limited_small hb ha
    have hsize := Nat.mul_le_mul_right (b^n) (room n (by unfold n; omega))
    rw [Nat.succ_mul] at hsize
    have := Nat.mul_le_mul_left ((b-1)*(n+n)+A) (Nat.pow_le_pow_right hbp hi)
    rw [Nat.pow_add]
    omega
  have all (i : Nat) : Limited b a H (b^i) (b^(n+n)) := by
    induction i with
    | zero => exact shallow 0 (Nat.zero_le _)
    | succ i ih =>
      by_cases small : i < n
      · exact shallow (i+1) small
      have hni : ℓ+ℓ+C ≤ i := Nat.le_of_not_lt small
      have hcost := Nat.mul_le_mul_left (b-1) hni
      rw [Nat.mul_add, Nat.mul_add] at hcost
      have := Nat.le_mul_of_pos_left C (by omega : 0 < b-1)
      have first : Block b (a-1) H (b^i) (b^ℓ) (b^ℓ) := by
        apply initial_descent hb hH (by omega) (by omega) (Nat.le_refl _)
        exact fun h _ s init => prev h s init
      have last : Block b a H (b^i) (b^ℓ) (b^(n+n)) :=
        initial_descent hb hH (by omega) (by omega) larger ih
      have full : Block b a H ((b-1+1)*b^i) (b^ℓ) (b^(n+n)) :=
        concatenate hb larger first last (b-1) (by omega)
      rw [show b-1+1 = b by omega, Nat.mul_comm b, ← Nat.pow_succ] at full
      exact full.limited hH
  intro lo hi x hle seg init
  exact all hi hle (Nat.le_of_lt (pow_grows hb hi)) seg init

/-- Explicit exponent growth. The constant depends only on the base and
the upper coefficient, not on the floor or the running time. -/
theorem crude_bound (hb : 2 ≤ b) (A : Nat) :
    ∃ C : Nat, 0 < C ∧ ∀ ℓ H : Nat, H < b^ℓ →
      Bounded b (A : Int) H (b^((ℓ+C)*6^(A+(b-1)*ℓ))) := by
  obtain ⟨u, big⟩ := affine_pow hb ((b-1)+(b-1)) A
  let C := u+A+1
  have hc : A < C := by unfold C; omega
  have room (n : Nat) (hn : C ≤ n) : (b-1)*(n+n)+A < b^n := by
    have h := big n (by unfold C at hn; omega)
    rw [Nat.add_mul] at h
    rwa [Nat.mul_add]
  refine ⟨C, by omega, ?_⟩
  intro ℓ H hH
  let D := (b-1)*ℓ
  have hbp : 0 < b := by omega
  have grow (k : Nat) (hk : k ≤ A+D) :
      Bounded b ((k : Int)-D) H (b^((ℓ+C)*6^k)) := by
    induction k with
    | zero =>
      apply Bounded.weaken (floor_invariant (a := (0 : Int)-D) hb hH (by unfold D; omega))
        (by omega) (Nat.le_refl _)
      apply Nat.pow_le_pow_right hbp
      simp
    | succ k ih =>
      let r := (ℓ+C)*6^k
      have hr : ℓ+C ≤ r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have hHr : H < b^r := Nat.lt_of_lt_of_le hH (Nat.pow_le_pow_right hbp (by omega))
      have old : Bounded b ((↑(k+1) : Int)-D-1) H (b^r) := by
        rw [show (↑(k+1) : Int)-D-1 = (k : Int)-D by omega]
        exact ih (by omega)
      apply Bounded.weaken (raise_coefficient (a := (↑(k+1) : Int)-D) hb
        (by omega : (↑(k+1) : Int)-D ≤ ↑A) hc room hHr old) (by omega) (Nat.le_refl _)
      apply Nat.pow_le_pow_right hbp
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      unfold r at *
      omega
  rw [show (A : Int) = ↑(A+D) - (D : Int) by omega]
  intro lo hi x hle seg init
  exact grow (A+D) (Nat.le_refl _) hle seg init

/-- Every finite reverse segment from the floor has a common strict
bound, even with arbitrary initial and final clocks. -/
theorem bounded (hb : 2 ≤ b) (a : Int) (H : Nat) : ∃ B : Nat, Bounded b a H B := by
  obtain ⟨C, _, bound⟩ := crude_bound hb a.toNat
  exact ⟨_, Bounded.weaken (bound H H (pow_grows hb H)) (by omega)
    (Nat.le_refl _) (Nat.le_refl _)⟩

end Classification.General.Reverse

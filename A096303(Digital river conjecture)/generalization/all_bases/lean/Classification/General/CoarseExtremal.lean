import Classification.General.ExtremalCell

/-!
Diagonal extraction using caps on fixed coarse resolutions. Grid depths
can grow arbitrarily fast relative to the scale at which a cap is known.
All conclusions concern cells of the original, untruncated record.
-/

namespace Classification.General.CoarseExtremal

open ExtremalCell Mass

/-- A cap only on the first D subdivisions from the top. -/
def CoarseCap (g : Grid) (M D : Nat) : Prop :=
  ∀ s h, Cell g s h → g.H ≤ h+D → Y g s h ≤ M * X g s h

/-- The coarse grid keeps the original mass units and evaluates each
    cumulative function at the corresponding fine-grid endpoint. -/
def trim (g : Grid) (D : Nat) (hd : D ≤ g.H) : Grid where
  b := g.b
  H := D
  base := g.base
  input := fun i => g.input (i*g.b^(g.H-D))
  output := fun i => g.output (i*g.b^(g.H-D))
  positive := by
    intro i j lt hj
    apply g.positive (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos g.base))
    have le := Nat.mul_le_mul_right (g.b^(g.H-D)) hj
    rw [Nat.mul_comm (g.b^D), Nat.pow_sub_mul_pow _ hd] at le
    exact le
  monotone := by
    intro i j le hj
    apply g.monotone (Nat.mul_le_mul_right _ le)
    have up := Nat.mul_le_mul_right (g.b^(g.H-D)) hj
    rw [Nat.mul_comm (g.b^D), Nat.pow_sub_mul_pow _ hd] at up
    exact up

variable {g : Grid} {P Q M D d E s h t k u v i j : Nat}

theorem input_trim (hd : D ≤ g.H) (s h : Nat) :
    X (trim g D hd) s h = X g (s*g.b^(g.H-D)) (h+(g.H-D)) := by
  simp only [X, span, trim, Nat.add_mul, Nat.pow_add]

theorem output_trim (hd : D ≤ g.H) (s h : Nat) :
    Y (trim g D hd) s h = Y g (s*g.b^(g.H-D)) (h+(g.H-D)) := by
  simp only [Y, span, trim, Nat.add_mul, Nat.pow_add]

theorem cell_trim (hd : D ≤ g.H) :
    Cell (trim g D hd) s h ↔ Cell g (s*g.b^(g.H-D)) (h+(g.H-D)) := by
  have top : g.b^g.H = g.b^D * g.b^(g.H-D) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hd]
  have pos : 0 < g.b^(g.H-D) := Nat.pow_pos g.base
  constructor
  · intro p
    have level : h ≤ D := p.level
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.pow_add]
      exact Nat.mul_dvd_mul_right p.aligned _
    · rw [Nat.pow_add, ← Nat.add_mul, top]
      exact Nat.mul_le_mul_right _ p.last
  · rintro ⟨level, aligned, last⟩
    rw [Nat.pow_add] at aligned
    rw [Nat.pow_add, ← Nat.add_mul, top] at last
    exact ⟨(by omega : h ≤ D), Nat.dvd_of_mul_dvd_mul_right pos aligned,
      Nat.le_of_mul_le_mul_right last pos⟩

theorem inside_trim (hd : D ≤ g.H) :
    Inside (trim g D hd) s h t k ↔
      Inside g (s*g.b^(g.H-D)) (h+(g.H-D)) (t*g.b^(g.H-D)) (k+(g.H-D)) := by
  have pos : 0 < g.b^(g.H-D) := Nat.pow_pos g.base
  constructor
  · rintro ⟨cell, level, left, right⟩
    refine ⟨(cell_trim hd).mp cell, by omega, Nat.mul_le_mul_right _ left, ?_⟩
    rw [Nat.pow_add, Nat.pow_add, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ right
  · rintro ⟨cell, level, left, right⟩
    rw [Nat.pow_add, Nat.pow_add, ← Nat.add_mul, ← Nat.add_mul] at right
    exact ⟨(cell_trim hd).mpr cell, by omega, Nat.le_of_mul_le_mul_right left pos,
      Nat.le_of_mul_le_mul_right right pos⟩

theorem CoarseCap.trimmed (cap : CoarseCap g M D) (hd : D ≤ g.H) :
    Cap (trim g D hd) M := by
  intro s h cell
  rw [input_trim, output_trim]
  exact cap _ _ ((cell_trim hd).mp cell) (by omega)

/-- Descendants inspected in the coarse grid lift exactly. Conversely,
    a fine descendant through the requested depth is aligned to that grid. -/
theorem lift_flat (hd : D ≤ g.H) (enough : d ≤ h) (flat : Flat (trim g D hd) E d s h) :
    Flat g E d (s*g.b^(g.H-D)) (h+(g.H-D)) := by
  intro t k inside levels
  have hk : g.H-D ≤ k := by omega
  obtain ⟨u, hu⟩ := Nat.dvd_trans (Nat.pow_dvd_pow g.b hk) inside.cell.aligned
  rw [Nat.mul_comm] at hu
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' hk
  rw [hu, hv] at inside ⊢
  have small := (inside_trim hd).mpr inside
  have le := flat u v small (by omega)
  rw [input_trim, output_trim, input_trim, output_trim] at le
  exact le

/-- The strict comparison avoids a loss of margin during diagonal selection. -/
abbrev High (g : Grid) (P Q s h : Nat) := P*X g s h < Q*Y g s h

theorem high_descendant (p : Cell g s h) (high : High g P Q s h) (hd : d ≤ h) :
    ∃ u, Inside g s h u (h-d) ∧ High g P Q u (h-d) := by
  apply Classical.byContradiction
  intro missing
  have prefixBound : ∀ i ≤ g.b^d,
      Q * span g.output s (cut g s h d i) ≤ P * span g.input s (cut g s h d i) := by
    intro i hi
    induction i with
    | zero => simp [cut_zero, span]
    | succ i ih =>
      have sub := p.cut_inside hd hi
      have last := sub.cell.last
      have size : cut g s h d i ≤ g.b^g.H :=
        Nat.le_trans (Nat.le_add_right _ _) last
      have left : s ≤ cut g s h d i := Nat.le_add_right _ _
      have right : cut g s h d i ≤ cut g s h d i + g.b^(h-d) := Nat.le_add_right _ _
      have one : Q * Y g (cut g s h d i) (h-d) ≤ P * X g (cut g s h d i) (h-d) :=
        Nat.le_of_not_gt fun better => missing ⟨_, sub, better⟩
      rw [cut_succ, span_add (g.monotone left size) (g.monotone right last),
        span_add (g.input_mono left size) (g.input_mono right last), Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (ih (Nat.le_of_lt hi)) one
  have total := prefixBound _ (Nat.le_refl _)
  rw [cut_end hd] at total
  exact Nat.not_le_of_gt high total

theorem high_flat (p : Cell g s h) (high : High g P Q s h)
    (cap : Cap g M) (he : 0 < E) (enough : (M*E+1)*d ≤ h) :
    ∃ t k, Inside g s h t k ∧ d ≤ k ∧ High g P Q t k ∧ Flat g E d t k := by
  have initial : Above g (Y g s h) (X g s h) s h := Nat.le_of_eq (Nat.mul_comm _ _)
  obtain ⟨t, k, sub, hk, ratio, flat⟩ := find_from p cap he initial enough
  refine ⟨t, k, sub, hk, ?_, flat⟩
  have strict := Nat.mul_lt_mul_of_pos_right high sub.cell.pos
  apply Nat.lt_of_mul_lt_mul_left (a := X g s h)
  calc
    _ = P * X g s h * X g t k := by ac_rfl
    _ < Q * Y g s h * X g t k := strict
    _ = Q * (Y g s h * X g t k) := Nat.mul_assoc _ _ _
    _ ≤ Q * (X g s h * Y g t k) := Nat.mul_le_mul_left _ ratio
    _ = _ := by ac_rfl

/-- The fixed starting interval is [a/b^level,(a+1)/b^level]. -/
def origin (g : Grid) (level a : Nat) := a*g.b^(g.H-level)

def HighAt (g : Grid) (P Q level a : Nat) :=
  High g P Q (origin g level a) (g.H-level)

/-- Spend d levels first to ensure shrinking cells, and reserve the
    remaining levels for the finite extremal argument. -/
def resolution (M level d : Nat) := level + d + (M*(d+1)+1)*d

structure Selected (g : Grid) (M P Q level a d s h : Nat) : Prop where
  inside : Inside g (origin g level a) (g.H-level) s h
  shrinks : level+d+h ≤ g.H
  remaining : d + (g.H-resolution M level d) ≤ h
  high : High g P Q s h
  cap : Y g s h ≤ M * X g s h
  flat : Flat g (d+1) d s h

variable {level a : Nat}

private theorem origin_cell (hl : level ≤ g.H) (ha : a < g.b^level) :
    Cell g (origin g level a) (g.H-level) := by
  have c := ((root g).cut_inside hl ha).cell
  simpa [origin, cut] using c

theorem select_cell (ha : a < g.b^level) (high : HighAt g P Q level a)
    (deep : resolution M level d ≤ g.H) (cap : CoarseCap g M (resolution M level d)) :
    ∃ s h, Selected g M P Q level a d s h := by
  let D := resolution M level d
  let w := g.H-D
  have hd : D ≤ g.H := deep
  have hl : level ≤ D := by unfold D resolution; omega
  let small := trim g D hd
  have p : Cell small (origin small level a) (D-level) := origin_cell (g := small) hl ha
  have sum : D-level + w = g.H-level := by unfold w; omega
  have eq : origin small level a * g.b^w = origin g level a := by
    change a*g.b^(D-level)*g.b^w = a*g.b^(g.H-level)
    rw [Nat.mul_assoc, ← Nat.pow_add, sum]
  have start : High small P Q (origin small level a) (D-level) := by
    unfold High
    rw [input_trim, output_trim, eq, sum]
    exact high
  have extra : d ≤ D-level := by unfold D resolution; omega
  obtain ⟨u, sub, hi⟩ := high_descendant p start extra
  have room : (M*(d+1)+1)*d ≤ D-level-d := by unfold D resolution; omega
  obtain ⟨s, h, next, enough, above, flat⟩ :=
    high_flat sub.cell hi (cap.trimmed hd) (Nat.succ_pos d) room
  have inside := (inside_trim hd).mp (sub.trans next)
  rw [eq, sum] at inside
  refine ⟨s*g.b^w, h+w, inside, ?_, ?_, ?_, ?_, lift_flat hd enough flat⟩
  · have := next.level
    omega
  · exact Nat.add_le_add_right enough w
  · unfold High at above
    rw [input_trim, output_trim] at above
    exact above
  · exact cap _ _ inside.cell (by change g.H ≤ h+w+D; unfold w; omega)

/-! The quantifier on the cutoff is inside the quantifier on resolution. -/

def Deep (G : Nat → Grid) := ∀ D, ∃ N, ∀ n ≥ N, D ≤ (G n).H

def FixedCaps (G : Nat → Grid) (M : Nat) :=
  ∀ D, ∃ N, ∀ n ≥ N, CoarseCap (G n) M D

def OftenHigh (G : Nat → Grid) (P Q level a : Nat) :=
  ∀ N, ∃ n ≥ N, HighAt (G n) P Q level a

structure Pick where
  sample : Nat
  start : Nat
  height : Nat

structure Diagonal (G : Nat → Grid) (M P Q level a : Nat) (p : Nat → Pick) : Prop where
  increasing : ∀ i j, i < j → (p i).sample < (p j).sample
  unused : ∀ k, resolution M level k + (k+1) ≤ (G (p k).sample).H
  selected : ∀ k, Selected (G (p k).sample) M P Q level a k (p k).start (p k).height

variable {G : Nat → Grid} {p : Nat → Pick}

private def reindex (next : Nat → Nat → Pick) : Nat → Pick
  | 0 => next 0 0
  | k+1 => next (k+1) ((reindex next k).sample+1)

/-- A single strictly increasing subsequence. At step k, no cap is used
    on the last k+1 grid levels, even for the selected sample. -/
theorem extract_with {R : Nat → Nat → Prop}
    (later : ∀ k, ∃ N, ∀ n ≥ N, R k n) (deep : Deep G) (caps : FixedCaps G M)
    (ha : ∀ n, a < (G n).b^level) (above : OftenHigh G P Q level a) :
    ∃ p, Diagonal G M P Q level a p ∧ ∀ k, R k (p k).sample := by
  have available : ∀ k N, ∃ z : Pick, N ≤ z.sample ∧
      resolution M level k + (k+1) ≤ (G z.sample).H ∧
      Selected (G z.sample) M P Q level a k z.start z.height ∧ R k z.sample := by
    intro k N
    obtain ⟨N₀, h₀⟩ := deep (resolution M level k + (k+1))
    obtain ⟨N₁, h₁⟩ := caps (resolution M level k)
    obtain ⟨N₂,h₂⟩ := later k
    obtain ⟨n, hn, hi⟩ := above (max (N+N₂) (max N₀ N₁))
    have enough := h₀ n (by omega)
    obtain ⟨s, h, sel⟩ := select_cell (ha n) hi (by omega) (h₁ n (by omega))
    exact ⟨⟨n, s, h⟩, (by omega : N ≤ n), enough, sel, h₂ n (by omega)⟩
  let next := fun k N => Classical.choose (available k N)
  let p := reindex next
  have step : ∀ k, (p k).sample < (p (k+1)).sample := by
    intro k
    exact (Classical.choose_spec (available (k+1) ((p k).sample+1))).1
  have chosen : ∀ k, resolution M level k + (k+1) ≤ (G (p k).sample).H ∧
      Selected (G (p k).sample) M P Q level a k (p k).start (p k).height ∧ R k (p k).sample := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (available 0 0)).2
    | succ k => exact (Classical.choose_spec (available (k+1) ((p k).sample+1))).2
  refine ⟨p, ⟨?_, fun k => (chosen k).1, fun k => (chosen k).2.1⟩, fun k => (chosen k).2.2⟩
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact Nat.lt_trans (ih l) (step j)
    · exact step i

theorem extract (deep : Deep G) (caps : FixedCaps G M)
    (ha : ∀ n, a < (G n).b^level) (above : OftenHigh G P Q level a) :
    ∃ p, Diagonal G M P Q level a p := by
  obtain ⟨p,diag,_⟩ := extract_with (R := fun _ _ => True)
    (fun _ => ⟨0,fun _ _ => trivial⟩) deep caps ha above
  exact ⟨p,diag⟩

theorem Diagonal.growth (seq : Diagonal G M P Q level a p) (k : Nat) :
    k ≤ (p k).sample ∧ level+k ≤ (G (p k).sample).H-(p k).height ∧
      k+(k+1) ≤ (p k).height := by
  have idx : k ≤ (p k).sample := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := seq.increasing k (k+1) (Nat.lt_succ_self k)
      omega
  have shrink := (seq.selected k).shrinks
  have remain := (seq.selected k).remaining
  have spare := seq.unused k
  exact ⟨idx, by omega, by omega⟩

theorem Diagonal.tends (seq : Diagonal G M P Q level a p) (D : Nat) :
    ∃ N, ∀ k ≥ N, D ≤ (p k).height ∧ D ≤ (G (p k).sample).H-(p k).height := by
  refine ⟨D, ?_⟩
  intro k hk
  obtain ⟨_, shrink, remain⟩ := seq.growth k
  exact ⟨by omega, by omega⟩

theorem Diagonal.close (seq : Diagonal G M P Q level a p) (k : Nat) {m : Nat}
    (hm : m ≤ k) (hij : i ≤ j) (hj : j ≤ (G (p k).sample).b^m) :
    Close (G (p k).sample) (k+1) (p k).start (p k).height
      (cut (G (p k).sample) (p k).start (p k).height m i)
      (cut (G (p k).sample) (p k).start (p k).height m j) := by
  have choice := seq.selected k
  have enough := (seq.growth k).2.2
  exact choice.flat.between choice.inside.cell (by omega) hm hij hj

/-- It suffices to know the cap at exactly one coarse level. Any violating
    parent would have a violating descendant at that level. -/
def LevelCap (g : Grid) (M D : Nat) :=
  ∀ s, Cell g s (g.H-D) → Y g s (g.H-D) ≤ M * X g s (g.H-D)

theorem LevelCap.coarse (cap : LevelCap g M D) : CoarseCap g M D := by
  intro s h p atMost
  apply Nat.le_of_not_gt
  intro violation
  have high : High g M 1 s h := by simpa [High] using violation
  obtain ⟨u, sub, bad⟩ := high_descendant p high (Nat.sub_le h (g.H-D))
  rw [Nat.sub_sub_self (by omega : g.H-D ≤ h)] at sub bad
  rw [High, Nat.one_mul] at bad
  exact Nat.not_lt_of_ge (cap u sub.cell) bad

def LevelCaps (G : Nat → Grid) (M : Nat) := ∀ D, ∃ N, ∀ n ≥ N, LevelCap (G n) M D

theorem LevelCaps.fixed (caps : LevelCaps G M) : FixedCaps G M := by
  intro D
  obtain ⟨N, hN⟩ := caps D
  exact ⟨N, fun n hn => (hN n hn).coarse⟩

/-! Specialization to record samples. Both cumulative functions have the
same denominator (geom z b)^(H n), which cancels from the ratio. -/

structure Records (b : Nat) (H : Nat → Nat) (y : Nat → Nat → Nat) : Prop where
  base : 1 < b
  deep : ∀ D, ∃ N, ∀ n ≥ N, D ≤ H n
  bounded : ∀ n i, i ≤ b^(H n) → y n i ≤ b^(H n)
  monotone : ∀ n i j, i ≤ j → j ≤ b^(H n) → y n i ≤ y n j

variable {b : Nat} {H : Nat → Nat} {y : Nat → Nat → Nat} {z : Weight}

def Records.grids (r : Records b H y) (hz : z.Valid) (n : Nat) : Grid :=
  let hb := Nat.lt_trans Nat.zero_lt_one r.base
  bernoulli z b (H n) hz hb (fun i => cumulative z b (H n) (y n i))
    (fun hij hj => cumulative_mono hz hb (r.monotone _ _ _ hij hj) (r.bounded _ _ hj))

/-- Any fixed aligned starting interval is allowed. The entire time
    domain corresponds to level and index both zero. -/
theorem Records.diagonal (r : Records b H y) (hz : z.Valid) (ha : a < b^level)
    (caps : LevelCaps (r.grids hz) M) (high : OftenHigh (r.grids hz) P Q level a) :
    ∃ p, Diagonal (r.grids hz) M P Q level a p :=
  extract r.deep caps.fixed (fun _ => ha) high

def TotalHigh (b : Nat) (H : Nat → Nat) (y : Nat → Nat → Nat)
    (z : Weight) (P Q : Nat) :=
  ∀ N, ∃ n ≥ N, P * (geom z b)^(H n) <
    Q * (cumulative z b (H n) (y n (b^(H n))) - cumulative z b (H n) (y n 0))

theorem Records.total (r : Records b H y) (hz : z.Valid) (caps : LevelCaps (r.grids hz) M)
    (high : TotalHigh b H y z P Q) :
    ∃ p, Diagonal (r.grids hz) M P Q 0 0 p := by
  apply r.diagonal hz (by simp) caps
  intro N
  obtain ⟨n, hn, test⟩ := high N
  refine ⟨n, hn, ?_⟩
  have hb := Nat.lt_trans Nat.zero_lt_one r.base
  simpa [HighAt, High, origin, Records.grids, bernoulli, X, Y, span,
    cumulative_zero, cumulative_top z hb] using test

variable {r : Records b H y} {hz : z.Valid}

/-- The normalized estimate holds simultaneously on the first k local
    generations. Its error after division by parent input is 1/(k+1). -/
theorem Diagonal.linear (seq : Diagonal (r.grids hz) M P Q level a p)
    (k : Nat) {m : Nat} (hm : m ≤ k) (hij : i ≤ j) (hj : j ≤ b^m) :
    Linear (r.grids hz (p k).sample) z (k+1) (p k).start (p k).height m i j := by
  have choice := seq.selected k
  have enough := (seq.growth k).2.2
  exact choice.flat.linear choice.inside.cell (by omega) hz rfl hm hij hj

/-- On any fixed subdivision a positive lower ratio gives strict increase
    of the sampled positions themselves for all sufficiently late picks. -/
theorem Diagonal.strict (seq : Diagonal (r.grids hz) M P Q level a p)
    (hp : 0 < P) (m : Nat) :
    ∃ N, ∀ k ≥ N, ∀ i j, i < j → j ≤ b^m →
      y (p k).sample (cut (r.grids hz (p k).sample) (p k).start (p k).height m i) <
      y (p k).sample (cut (r.grids hz (p k).sample) (p k).start (p k).height m j) := by
  refine ⟨max m ((geom z b)^m*Q), ?_⟩
  intro k hk i j hij hj
  have choice := seq.selected k
  have enough := (seq.growth k).2.2
  have margin : (geom z b)^m * Q < (k+1)*P := by
    have hmul := Nat.mul_le_mul_left (k+1) hp
    rw [Nat.mul_one] at hmul
    omega
  have mass := choice.flat.strict choice.inside.cell (child_bound hz rfl) (by omega)
    (by omega : m ≤ k) (Nat.le_of_lt choice.high) margin hij hj
  let grid := r.grids hz (p k).sample
  have last : cut grid (p k).start (p k).height m j ≤ grid.b^grid.H := by
    apply Nat.le_trans _ choice.inside.cell.last
    rw [← cut_end (by omega : m ≤ (p k).height)]
    exact cut_mono hj
  have first := Nat.le_trans (cut_mono (Nat.le_of_lt hij)) last
  apply Nat.lt_of_not_le
  intro back
  exact Nat.not_le_of_gt mass
    (cumulative_mono hz (Nat.lt_trans Nat.zero_lt_one r.base) back (r.bounded _ _ first))

end Classification.General.CoarseExtremal

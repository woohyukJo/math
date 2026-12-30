import Classification.General.MassGrid

/-!
Finite extraction on an aligned b-ary grid. A cell of remaining depth h
starts at a multiple of b^h in the finest grid. Its two masses are
differences of cumulative integer values, so subdivision is additive.
-/

namespace Classification.General.ExtremalCell

structure Grid where
  b : Nat
  H : Nat
  base : 0 < b
  input : Nat → Nat
  output : Nat → Nat
  positive : ∀ {i j}, i < j → j ≤ b^H → input i < input j
  monotone : ∀ {i j}, i ≤ j → j ≤ b^H → output i ≤ output j

def span (f : Nat → Nat) (i j : Nat) := f j - f i

def X (g : Grid) (s h : Nat) := span g.input s (s+g.b^h)
def Y (g : Grid) (s h : Nat) := span g.output s (s+g.b^h)

structure Cell (g : Grid) (s h : Nat) : Prop where
  level : h ≤ g.H
  aligned : g.b^h ∣ s
  last : s+g.b^h ≤ g.b^g.H

structure Inside (g : Grid) (s h t k : Nat) : Prop where
  cell : Cell g t k
  level : k ≤ h
  left : s ≤ t
  right : t+g.b^k ≤ s+g.b^h

/-- P/Q is the lower bound on the mass ratio. -/
abbrev Above (g : Grid) (P Q s h : Nat) := P * X g s h ≤ Q * Y g s h

abbrev Cap (g : Grid) (M : Nat) := ∀ s h, Cell g s h → Y g s h ≤ M * X g s h

/-- Every descendant at most d levels below has ratio at most
    Y(s,h)/X(s,h) + 1/E, written with cleared denominators. -/
def Flat (g : Grid) (E d s h : Nat) : Prop :=
  ∀ t k, Inside g s h t k → h ≤ k+d →
    E * X g s h * Y g t k ≤ (E * Y g s h + X g s h) * X g t k

variable {g : Grid} {E d M P Q s h t k i j u v : Nat}

theorem root (g : Grid) : Cell g 0 g.H :=
  ⟨Nat.le_refl _, Nat.dvd_zero _, by simp⟩

theorem Cell.pos (p : Cell g s h) : 0 < X g s h :=
  Nat.sub_pos_of_lt (g.positive (Nat.lt_add_of_pos_right (Nat.pow_pos g.base)) p.last)

theorem Cell.inside (p : Cell g s h) : Inside g s h s h :=
  ⟨p, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Inside.trans (p : Inside g s h t k) (q : Inside g t k u v) :
    Inside g s h u v :=
  ⟨q.cell, Nat.le_trans q.level p.level, Nat.le_trans p.left q.left,
    Nat.le_trans q.right p.right⟩

private theorem rise {x y a b n : Nat} (he : 0 < E) (hx : 0 < x)
    (above : P*x ≤ Q*y) (score : n*x ≤ E*y)
    (jump : (E*y+x)*a < E*x*b) :
    P*a ≤ Q*b ∧ (n+1)*a ≤ E*b := by
  have ratio : y*a ≤ x*b := by
    apply Nat.le_of_mul_le_mul_left _ he
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_of_lt jump)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hx
    calc
      _ = P*x*a := by ac_rfl
      _ ≤ Q*y*a := Nat.mul_le_mul_right _ above
      _ = Q*(y*a) := Nat.mul_assoc _ _ _
      _ ≤ Q*(x*b) := Nat.mul_le_mul_left _ ratio
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ hx
    calc
      _ = (n+1)*x*a := by ac_rfl
      _ ≤ (E*y+x)*a := by
        rw [Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right score _)
      _ ≤ E*x*b := Nat.le_of_lt jump
      _ = _ := by ac_rfl

/-- Start at any aligned cell. Each unsuccessful choice costs at most
    d levels and raises the ratio by more than 1/E. Even after E*M
    jumps there is still room to inspect d further levels. -/
theorem find_from (p : Cell g s h) (cap : Cap g M) (he : 0 < E)
    (above : Above g P Q s h) (depth : (M*E+1)*d ≤ h) :
    ∃ u v, Inside g s h u v ∧ d ≤ v ∧ Above g P Q u v ∧ Flat g E d u v := by
  apply Classical.byContradiction
  intro missing
  have run : ∀ n, n ≤ M*E+1 →
      ∃ u v, Inside g s h u v ∧ h ≤ v+n*d ∧ Above g P Q u v ∧ n*X g u v ≤ E*Y g u v := by
    intro n
    induction n with
    | zero => intro _; exact ⟨s, h, p.inside, by simp, above, by simp⟩
    | succ n ih =>
      intro bound
      obtain ⟨u, v, inside, cost, high, score⟩ := ih (by omega)
      have enough : d ≤ v := by
        have hn := Nat.le_trans (Nat.mul_le_mul_right d bound) depth
        rw [Nat.succ_mul] at hn
        omega
      have bad : ¬Flat g E d u v := fun flat => missing ⟨u, v, inside, enough, high, flat⟩
      unfold Flat at bad
      obtain ⟨t, ht⟩ := Classical.not_forall.mp bad
      obtain ⟨k, hk⟩ := Classical.not_forall.mp ht
      obtain ⟨sub, hn⟩ := Classical.not_imp.mp hk
      obtain ⟨steps, jump⟩ := Classical.not_imp.mp hn
      obtain ⟨high', score'⟩ := rise he inside.cell.pos high score (Nat.lt_of_not_le jump)
      exact ⟨t, k, inside.trans sub, by rw [Nat.succ_mul]; omega, high', score'⟩
  obtain ⟨u, v, inside, _, _, score⟩ := run _ (Nat.le_refl _)
  have upper := Nat.le_trans score (Nat.mul_le_mul_left E (cap u v inside.cell))
  rw [Nat.succ_mul, ← Nat.mul_assoc E, Nat.mul_comm E M] at upper
  have := inside.cell.pos
  omega

theorem find (cap : Cap g M) (he : 0 < E) (_hq : 0 < Q)
    (above : Above g P Q 0 g.H) (depth : (M*E+1)*d ≤ g.H) :
    ∃ s h, Cell g s h ∧ d ≤ h ∧ Above g P Q s h ∧ Flat g E d s h := by
  obtain ⟨s, h, sub, enough, high, flat⟩ := find_from (root g) cap he above depth
  exact ⟨s, h, sub.cell, enough, high, flat⟩

/-- Local cut i at subdivision depth n, in finest-grid indices. -/
def cut (g : Grid) (s h n i : Nat) := s+i*g.b^(h-n)

variable {n : Nat}

theorem cut_zero (g : Grid) (s h n : Nat) : cut g s h n 0 = s := by simp [cut]

theorem cut_end (hn : n ≤ h) : cut g s h n (g.b^n) = s+g.b^h := by
  rw [cut, Nat.mul_comm, Nat.pow_sub_mul_pow _ hn]

theorem cut_succ (g : Grid) (s h n i : Nat) :
    cut g s h n (i+1) = cut g s h n i + g.b^(h-n) := by
  rw [cut, cut, Nat.succ_mul, Nat.add_assoc]

theorem cut_mono (hij : i ≤ j) : cut g s h n i ≤ cut g s h n j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem Cell.cut_inside (p : Cell g s h) (hn : n ≤ h) (hi : i < g.b^n) :
    Inside g s h (cut g s h n i) (h-n) := by
  have last : cut g s h n i + g.b^(h-n) ≤ s+g.b^h := by
    rw [← cut_succ, ← cut_end hn]
    exact cut_mono hi
  have align := Nat.dvd_trans (Nat.pow_dvd_pow g.b (Nat.sub_le h n)) p.aligned
  exact ⟨⟨Nat.le_trans (Nat.sub_le _ _) p.level, Nat.dvd_add align (Nat.dvd_mul_left _ _),
    Nat.le_trans last p.last⟩, Nat.sub_le _ _, Nat.le_add_right _ _, last⟩

theorem Grid.input_mono (g : Grid) (hij : i ≤ j) (hj : j ≤ g.b^g.H) :
    g.input i ≤ g.input j := by
  rcases Nat.lt_or_eq_of_le hij with lt | rfl
  · exact Nat.le_of_lt (g.positive lt hj)
  · exact Nat.le_refl _

theorem span_add {f : Nat → Nat} (a : f i ≤ f j) (b : f j ≤ f k) :
    span f i k = span f i j + span f j k := by unfold span; omega

private theorem sum_bounds {p q a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) (last : c ≤ g.b^g.H)
    (left : p * span g.output a b ≤ q * span g.input a b)
    (right : p * span g.output b c ≤ q * span g.input b c) :
    p * span g.output a c ≤ q * span g.input a c := by
  have hb := Nat.le_trans bc last
  rw [span_add (g.monotone ab hb) (g.monotone bc last),
      span_add (g.input_mono ab hb) (g.input_mono bc last), Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add left right

/-- Sum the upper bounds on the consecutive subcells of any interval. -/
theorem Flat.upper (f : Flat g E d s h) (p : Cell g s h) (hd : d ≤ h) (hn : n ≤ d)
    (hij : i ≤ j) (hj : j ≤ g.b^n) :
    E * X g s h * span g.output (cut g s h n i) (cut g s h n j) ≤
      (E * Y g s h + X g s h) * span g.input (cut g s h n i) (cut g s h n j) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi, span]
  | succ j ih =>
    by_cases eq : i = j+1
    · simp [eq, span]
    have hi : i ≤ j := by omega
    have child := p.cut_inside (Nat.le_trans hn hd) hj
    have one := f _ _ child (by omega)
    rw [cut_succ]
    exact sum_bounds (cut_mono hi) (Nat.le_add_right _ _) child.cell.last
      (ih hi (Nat.le_of_lt hj)) one

/-- This is |ΔY − (Y/X)ΔX| ≤ X/E with common denominator E X. -/
def Close (g : Grid) (E s h i j : Nat) :=
  (((E*X g s h*span g.output i j : Nat) : Int) -
    (E*Y g s h*span g.input i j : Nat)).natAbs ≤ X g s h * X g s h

/- The parent has exactly X² units of unused allowance. The middle interval
   can account for no more than this amount since both complements obey
   the same upper bound. -/
private theorem complement {A B x y x₀ y₀ x₁ y₁ : Nat}
    (sumX : A = x₀+x+x₁) (sumY : B = y₀+y+y₁)
    (left : E*A*y₀ ≤ (E*B+A)*x₀) (middle : E*A*y ≤ (E*B+A)*x)
    (right : E*A*y₁ ≤ (E*B+A)*x₁) :
    (((E*A*y : Nat) : Int) - (E*B*x : Nat)).natAbs ≤ A*A := by
  have total : E*A*(y₀+y+y₁) + A*A = (E*B+A)*(x₀+x+x₁) := by
    rw [← sumY, ← sumX, Nat.add_mul, Nat.mul_right_comm E]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add (E*B+A), Nat.mul_add (E*B+A)] at total
  have lo : (E*B+A)*x ≤ E*A*y + A*A := by omega
  rw [Nat.add_mul] at middle lo
  have size := Nat.mul_le_mul_left A (by omega : x ≤ A)
  omega

theorem Flat.between (f : Flat g E d s h) (p : Cell g s h) (hd : d ≤ h) (hn : n ≤ d)
    (hij : i ≤ j) (hj : j ≤ g.b^n) :
    Close g E s h (cut g s h n i) (cut g s h n j) := by
  have hi := Nat.le_trans hij hj
  have left := f.upper p hd hn (Nat.zero_le i) hi
  have mid := f.upper p hd hn hij hj
  have right := f.upper p hd hn hj (Nat.le_refl _)
  rw [cut_zero] at left
  rw [cut_end (Nat.le_trans hn hd)] at right
  have a : s ≤ cut g s h n i := Nat.le_add_right _ _
  have b : cut g s h n i ≤ cut g s h n j := cut_mono hij
  have c : cut g s h n j ≤ s+g.b^h := by
    rw [← cut_end (Nat.le_trans hn hd)]
    exact cut_mono hj
  have bj := Nat.le_trans c p.last
  have bi := Nat.le_trans b bj
  refine complement ?_ ?_ left mid right
  · rw [← span_add (g.input_mono a bi) (g.input_mono b bj),
      ← span_add (g.input_mono (Nat.le_trans a b) bj) (g.input_mono c p.last)]
    rfl
  · rw [← span_add (g.monotone a bi) (g.monotone b bj),
      ← span_add (g.monotone (Nat.le_trans a b) bj) (g.monotone c p.last)]
    rfl

theorem Flat.prefix (f : Flat g E d s h) (p : Cell g s h) (hd : d ≤ h) (hn : n ≤ d)
    (hi : i ≤ g.b^n) : Close g E s h s (cut g s h n i) := by
  simpa only [cut_zero] using f.between p hd hn (Nat.zero_le i) hi

/-- The child hypothesis is only needed for relative error and strict
    increase. The absolute estimates above apply without this hypothesis. -/
def ChildBound (g : Grid) (K : Nat) : Prop :=
  ∀ s h, Cell g s (h+1) → ∀ i < g.b, X g s (h+1) ≤ K * X g (s+i*g.b^h) h

variable {K : Nat}

theorem ChildBound.descend (bound : ChildBound g K) (p : Cell g s h) (hn : n ≤ h)
    (hi : i < g.b^n) : X g s h ≤ K^n * X g (cut g s h n i) (h-n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [show i = 0 by omega, cut_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ n ih =>
    have hq : i/g.b < g.b^n := by
      rw [Nat.pow_succ] at hi
      exact (Nat.div_lt_iff_lt_mul g.base).mpr hi
    have mid := p.cut_inside (by omega : n ≤ h) hq
    have first := ih (by omega) hq
    have level : h-n = h-(n+1)+1 := by omega
    have parent := mid.cell
    rw [level] at parent first
    have last := bound _ _ parent _ (Nat.mod_lt i g.base)
    have eq : cut g s h n (i/g.b) + i%g.b*g.b^(h-(n+1)) = cut g s h (n+1) i := by
      unfold cut
      rw [level, Nat.pow_succ', Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul,
        Nat.mul_comm (i/g.b), Nat.div_add_mod]
    rw [eq] at last
    rw [Nat.pow_succ K, Nat.mul_assoc]
    exact Nat.le_trans first (Nat.mul_le_mul_left _ last)

/-- At depth n the lower error on a single ratio is at most K^n/E. -/
theorem Flat.lower (f : Flat g E d s h) (p : Cell g s h) (bound : ChildBound g K)
    (hd : d ≤ h) (hn : n ≤ d) (hi : i < g.b^n) :
    E * Y g s h * X g (cut g s h n i) (h-n) ≤
      E * X g s h * Y g (cut g s h n i) (h-n) +
      K^n * X g s h * X g (cut g s h n i) (h-n) := by
  have close := f.between p hd hn (Nat.le_succ i) hi
  rw [cut_succ] at close
  change (((E * X g s h * Y g (cut g s h n i) (h-n) : Nat) : Int) -
    (E * Y g s h * X g (cut g s h n i) (h-n) : Nat)).natAbs ≤ X g s h * X g s h at close
  have size := Nat.mul_le_mul_left (X g s h) (bound.descend p (Nat.le_trans hn hd) hi)
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at size
  omega

/-- A positive starting ratio bounded away from the mesh error forces
    a strict output increase between any two distinct grid cuts. -/
theorem Flat.strict (f : Flat g E d s h) (p : Cell g s h) (bound : ChildBound g K)
    (hd : d ≤ h) (hn : n ≤ d) (high : Above g P Q s h) (margin : K^n*Q < E*P)
    (hij : i < j) (hj : j ≤ g.b^n) :
    g.output (cut g s h n i) < g.output (cut g s h n j) := by
  have hi := Nat.lt_of_lt_of_le hij hj
  have child := p.cut_inside (Nat.le_trans hn hd) hi
  have hlast : cut g s h n j ≤ g.b^g.H := by
    apply Nat.le_trans _ p.last
    rw [← cut_end (Nat.le_trans hn hd)]
    exact cut_mono hj
  apply Nat.lt_of_lt_of_le _ (g.monotone (cut_mono hij) hlast)
  rw [cut_succ, ← Nat.sub_pos_iff_lt]
  apply Nat.zero_lt_of_ne_zero
  intro eq
  change Y g (cut g s h n i) (h-n) = 0 at eq
  have lo := f.lower p bound hd hn hi
  rw [eq, Nat.mul_zero, Nat.zero_add] at lo
  have upper := Nat.le_of_mul_le_mul_right lo child.cell.pos
  have impossible : E*P*X g s h ≤ K^n*Q*X g s h := by
    calc
      _ = E*(P*X g s h) := Nat.mul_assoc _ _ _
      _ ≤ E*(Q*Y g s h) := Nat.mul_le_mul_left _ high
      _ = Q*(E*Y g s h) := Nat.mul_left_comm _ _ _
      _ ≤ Q*(K^n*X g s h) := Nat.mul_le_mul_left _ upper
      _ = _ := by ac_rfl
  exact Nat.not_le_of_gt margin (Nat.le_of_mul_le_mul_right impossible p.pos)

/-! Bernoulli grids. Only MassGrid is used, with no finite tables. -/

open Mass

def bernoulli (z : Weight) (b H : Nat) (hz : z.Valid) (hb : 0 < b)
    (out : Nat → Nat) (mono : ∀ {i j}, i ≤ j → j ≤ b^H → out i ≤ out j) : Grid :=
  ⟨b, H, hb, cumulative z b H, out, fun a c => cumulative_strict hz hb a c, mono⟩

variable {z : Weight} {b m a : Nat}

private theorem digit_split (hz : z.Valid) (ha : a < b) (hi : i ≤ b^h) :
    cumulative z b (h+1) (a*b^h+i) =
      before z b a * (geom z b)^h + digit z b a * cumulative z b h i := by
  have hb : 0 < b := by omega
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  · rw [cumulative, Nat.mul_comm a, Nat.mul_add_div (Nat.pow_pos hb),
      Nat.div_eq_of_lt lt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  · rw [eq, ← Nat.succ_mul, cumulative, Nat.mul_div_left _ (Nat.pow_pos hb), Nat.mul_mod_left,
      cumulative_zero, cumulative_top z hb, before_succ hz ha, Nat.add_mul,
      Nat.mul_zero, Nat.add_zero]

/-- Removing a prefix leaves a single positive factor, independent of the cut. -/
theorem prefix_factor (hz : z.Valid) (hb : 0 < b) (ha : a < b^m) (h : Nat) :
    ∃ w : Nat, 0 < w ∧ ∀ i ≤ b^h,
      cumulative z b (m+h) (a*b^h+i) =
        cumulative z b (m+h) (a*b^h) + w * cumulative z b h i := by
  induction m generalizing a with
  | zero =>
    rw [Nat.pow_zero] at ha
    exact ⟨1, Nat.zero_lt_one, fun i _ => by simp [show a = 0 by omega, cumulative_zero]⟩
  | succ m ih =>
    have hq : a/b^m < b := by
      rw [Nat.pow_succ'] at ha
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos hb)).mpr ha
    have rem := Nat.mod_lt a (Nat.pow_pos hb (n := m))
    obtain ⟨w, hw, hprefix⟩ := ih rem
    have top : a%b^m * b^h + b^h ≤ b^(m+h) := by
      rw [← Nat.succ_mul, Nat.pow_add]
      exact Nat.mul_le_mul_right _ rem
    have start : a*b^h = a/b^m*b^(m+h) + a%b^m*b^h := by
      rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (a/b^m),
        Nat.div_add_mod]
    refine ⟨digit z b (a/b^m)*w, Nat.mul_pos (digit_pos hz _ _) hw, ?_⟩
    intro i hi
    rw [Nat.succ_add, start, Nat.add_assoc, digit_split hz hq (by omega),
      digit_split hz hq (by omega), hprefix i hi, Nat.mul_add,
      ← Nat.add_assoc, Nat.mul_assoc (digit z b (a/b^m)) w]

theorem Cell.factor (p : Cell g s h) (hz : z.Valid)
    (input : g.input = cumulative z g.b g.H) :
    ∃ w : Nat, 0 < w ∧ ∀ i ≤ g.b^h, span g.input s (s+i) = w*cumulative z g.b h i := by
  obtain ⟨a, ha⟩ := p.aligned
  rw [Nat.mul_comm] at ha
  have bound := p.last
  rw [ha, ← Nat.succ_mul, ← Nat.pow_sub_mul_pow g.b p.level] at bound
  have lt : a < g.b^(g.H-h) := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos g.base)
  obtain ⟨w, pos, spec⟩ := prefix_factor hz g.base lt h
  refine ⟨w, pos, ?_⟩
  intro i hi
  rw [Nat.sub_add_cancel p.level] at spec
  rw [span, input, ha, spec i hi, Nat.add_sub_cancel_left]

/-- The normalized input mass of every local cut is exactly V_z on the
    local grid. The prefix and the remaining depth cancel. -/
theorem Cell.profile (p : Cell g s h) (hz : z.Valid)
    (input : g.input = cumulative z g.b g.H) (hn : n ≤ h) (hi : i ≤ g.b^n) :
    span g.input s (cut g s h n i) * (geom z g.b)^n =
      X g s h * cumulative z g.b n i := by
  obtain ⟨w, _, spec⟩ := p.factor hz input
  have size : i*g.b^(h-n) ≤ g.b^h := by
    have le := Nat.mul_le_mul_right (g.b^(h-n)) hi
    rw [Nat.mul_comm (g.b^n), Nat.pow_sub_mul_pow _ hn] at le
    exact le
  have fine := cumulative_refine z g.base hi (h-n)
  rw [Nat.add_sub_of_le hn] at fine
  rw [cut, spec _ size, fine, X, spec _ (Nat.le_refl _), cumulative_top z g.base,
    ← Nat.pow_sub_mul_pow (geom z g.b) hn]
  ac_rfl

theorem Cell.profile_between (p : Cell g s h) (hz : z.Valid)
    (input : g.input = cumulative z g.b g.H) (hn : n ≤ h)
    (hij : i ≤ j) (hj : j ≤ g.b^n) :
    span g.input (cut g s h n i) (cut g s h n j) * (geom z g.b)^n =
      X g s h * span (cumulative z g.b n) i j := by
  have last : cut g s h n j ≤ g.b^g.H := by
    apply Nat.le_trans _ p.last
    rw [← cut_end hn]
    exact cut_mono hj
  have hi := Nat.le_trans (cut_mono hij) last
  have start : s ≤ cut g s h n i := Nat.le_add_right s _
  have split := span_add (g.input_mono start hi)
    (g.input_mono (cut_mono hij) last)
  have whole := p.profile hz input hn hj
  rw [split, Nat.add_mul, p.profile hz input hn (Nat.le_trans hij hj)] at whole
  change _ = X g s h * (cumulative z g.b n j - cumulative z g.b n i)
  rw [Nat.mul_sub_left_distrib, ← whole, Nat.add_sub_cancel_left]

theorem child_bound (hz : z.Valid) (input : g.input = cumulative z g.b g.H) :
    ChildBound g (geom z g.b) := by
  intro s h p i hi
  have endCut : i+1 ≤ g.b^1 := by rw [Nat.pow_one]; exact hi
  have eq := p.profile_between hz input (by omega : 1 ≤ h+1) (Nat.le_succ i) endCut
  have pos := Nat.sub_pos_of_lt (cumulative_strict hz g.base (Nat.lt_succ_self i) endCut)
  have low := Nat.mul_le_mul_left (X g s (h+1)) pos
  change _ ≤ X g s (h+1) * span (cumulative z g.b 1) i (i+1) at low
  rw [Nat.mul_one, ← eq, Nat.pow_one, cut_succ, cut, Nat.add_sub_cancel, Nat.mul_comm] at low
  exact low

private theorem cancel_profile {A B x y G w : Nat} (pos : 0 < A)
    (eq : x*G = A*w)
    (close : (((E*A*y : Nat) : Int) - (E*B*x : Nat)).natAbs ≤ A*A) :
    (((E*G*y : Nat) : Int) - (E*B*w : Nat)).natAbs ≤ A*G := by
  have left := Nat.mul_le_mul_right G (by omega : E*A*y ≤ E*B*x + A*A)
  have right := Nat.mul_le_mul_right G (by omega : E*B*x ≤ E*A*y + A*A)
  have e₁ : E*A*y*G = E*G*y*A := by ac_rfl
  have e₂ : E*B*x*G = E*B*w*A := by rw [Nat.mul_assoc (E*B), eq]; ac_rfl
  have e₃ : A*A*G = A*G*A := by ac_rfl
  rw [Nat.add_mul, e₁, e₂, e₃, ← Nat.add_mul] at left right
  have := Nat.le_of_mul_le_mul_right left pos
  have := Nat.le_of_mul_le_mul_right right pos
  omega

/-- With Bernoulli input, |ΔY − Y(parent) ΔV_z| ≤ X(parent)/E.
    Here ΔV_z uses the local grid of depth n, with denominator geom^n. -/
def Linear (g : Grid) (z : Weight) (E s h n i j : Nat) :=
  (((E * (geom z g.b)^n *
    span g.output (cut g s h n i) (cut g s h n j) : Nat) : Int) -
      (E * Y g s h * span (cumulative z g.b n) i j : Nat)).natAbs ≤
    X g s h * (geom z g.b)^n

theorem Flat.linear (f : Flat g E d s h) (p : Cell g s h) (hd : d ≤ h)
    (hz : z.Valid) (input : g.input = cumulative z g.b g.H) (hn : n ≤ d)
    (hij : i ≤ j) (hj : j ≤ g.b^n) : Linear g z E s h n i j :=
  cancel_profile p.pos (p.profile_between hz input (Nat.le_trans hn hd) hij hj)
    (f.between p hd hn hij hj)

/-- Different subdivision depths can always use the common d-grid. -/
theorem cut_refine (hd : d ≤ h) (hn : n ≤ d) (hi : i ≤ g.b^n) :
    i*g.b^(d-n) ≤ g.b^d ∧ cut g s h n i = cut g s h d (i*g.b^(d-n)) := by
  constructor
  · have le := Nat.mul_le_mul_right (g.b^(d-n)) hi
    rw [Nat.mul_comm (g.b^n), Nat.pow_sub_mul_pow _ hn] at le
    exact le
  · unfold cut
    rw [Nat.mul_assoc, ← Nat.pow_add, show d-n+(h-d) = h-n by omega]

theorem Flat.mixed (f : Flat g E d s h) (p : Cell g s h) (hd : d ≤ h)
    (hn : n ≤ d) (hm : m ≤ d) (hi : i ≤ g.b^n) (hj : j ≤ g.b^m)
    (order : cut g s h n i ≤ cut g s h m j) :
    Close g E s h (cut g s h n i) (cut g s h m j) := by
  obtain ⟨_, e₁⟩ := cut_refine (s := s) hd hn hi
  obtain ⟨endCut, e₂⟩ := cut_refine (s := s) hd hm hj
  rw [e₁, e₂] at order ⊢
  apply f.between p hd (Nat.le_refl _) _ endCut
  unfold cut at order
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left order) (Nat.pow_pos g.base)

/-- A finite substitute for the local linearity step. The last clause
    gives strict increase whenever the chosen resolution permits it. -/
theorem find_bernoulli (hz : z.Valid) (input : g.input = cumulative z g.b g.H)
    (cap : Cap g M) (he : 0 < E) (hq : 0 < Q)
    (above : Above g P Q 0 g.H) (depth : (M*E+1)*d ≤ g.H) :
    ∃ s h, Cell g s h ∧ d ≤ h ∧ Above g P Q s h ∧ Flat g E d s h ∧
      (∀ n ≤ d, ∀ i j, i ≤ j → j ≤ g.b^n → Linear g z E s h n i j) ∧
      ∀ n ≤ d, (geom z g.b)^n*Q < E*P → ∀ i j, i < j → j ≤ g.b^n →
        g.output (cut g s h n i) < g.output (cut g s h n j) := by
  obtain ⟨s, h, p, enough, high, flat⟩ := find cap he hq above depth
  exact ⟨s, h, p, enough, high, flat,
    fun _ hn _ _ hij hj => flat.linear p enough hz input hn hij hj,
    fun _ hn margin _ _ hij hj =>
      flat.strict p (child_bound hz input) enough hn high margin hij hj⟩

end Classification.General.ExtremalCell

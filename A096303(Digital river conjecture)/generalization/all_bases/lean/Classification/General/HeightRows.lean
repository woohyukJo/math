import Init

/-!
Consecutive usable heights in FastPlacement §4. Put B = S / K and
R = B / D. Each of B complete rows contains an explicitly selected
interval of R heights. The lists below permit direct counting and
avoidance of finite exceptional sets, including overlapping covers.
-/

namespace Classification.General.HeightRows

variable {D K S B R Z i j r s : Nat}

/-- The least height whose D-multiple is at least x, when D is positive. -/
def ceilHeight (D x : Nat) := (x + (D - 1)) / D

theorem ceil_bounds (hD : 0 < D) (x : Nat) :
    x ≤ D * ceilHeight D x ∧ D * ceilHeight D x < x + D := by
  have h := Nat.div_add_mod (x + (D - 1)) D
  have hr := Nat.mod_lt (x + (D - 1)) hD
  unfold ceilHeight
  omega

theorem ceil_le_iff (hD : 0 < D) {x : Nat} : ceilHeight D x ≤ r ↔ x ≤ D*r := by
  obtain ⟨lo, hi⟩ := ceil_bounds hD x
  constructor
  · exact fun h => Nat.le_trans lo (Nat.mul_le_mul_left D h)
  · intro h
    by_cases hlt : r < ceilHeight D x
    · have hm := Nat.mul_le_mul_left D hlt
      rw [Nat.mul_succ] at hm
      omega
    omega

def rowStart (D S B Z i : Nat) := ceilHeight D (Z + i*S + 3*B)

def row (D S B R Z i : Nat) : List Nat := List.range' (rowStart D S B Z i) R

def selected (D S B R Z : Nat) : List Nat :=
  (List.range' (2*B) B).flatMap (row D S B R Z)

/-- The entire half-open interval of heights, before selecting rows. -/
def interval (D S B Z : Nat) : List Nat :=
  let lo := ceilHeight D (Z + 2*B*S)
  let hi := ceilHeight D (Z + 3*B*S)
  List.range' lo (hi - lo)

theorem mem_row :
    r ∈ row D S B R Z i ↔ rowStart D S B Z i ≤ r ∧ r < rowStart D S B Z i + R :=
  List.mem_range'_1

theorem length_row : (row D S B R Z i).length = R := List.length_range'

theorem mem_selected :
    r ∈ selected D S B R Z ↔ ∃ i : Nat, 2*B ≤ i ∧ i < 3*B ∧ r ∈ row D S B R Z i := by
  simp only [selected, List.mem_flatMap, List.mem_range'_1, and_assoc,
    show 2*B+B = 3*B by omega]

theorem length_selected : (selected D S B R Z).length = B*R := by
  have aux (xs : List Nat) : (xs.flatMap (row D S B R Z)).length = xs.length * R := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, length_row, ih, List.length_cons, Nat.succ_mul]
      omega
  rw [selected, aux, List.length_range']

theorem mem_interval (hD : 0 < D) :
    r ∈ interval D S B Z ↔ Z + 2*B*S ≤ D*r ∧ D*r < Z + 3*B*S := by
  have bounds (x y : Nat) :
      r ∈ List.range' (ceilHeight D x) (ceilHeight D y - ceilHeight D x) ↔
        x ≤ D*r ∧ D*r < y := by
    have hi : D*r < y ↔ ¬ ceilHeight D y ≤ r := by rw [← Nat.not_le, ceil_le_iff hD]
    rw [List.mem_range'_1, ← ceil_le_iff hD, hi]
    omega
  exact bounds _ _

theorem nodup_interval : (interval D S B Z).Nodup := List.nodup_range' 1

/-- S ≥ K*D already guarantees a positive number of heights per row. -/
structure Grid (D K S B R : Nat) : Prop where
  modulus : 0 < D
  denominator : 6 ≤ K
  size : K * D ≤ S
  rows : B = S / K
  count : R = B / D

theorem grid (hD : 0 < D) (hK : 6 ≤ K) (hS : K*D ≤ S) :
    Grid D K S (S/K) (S/K/D) := ⟨hD, hK, hS, rfl, rfl⟩

namespace Grid

variable (G : Grid D K S B R)

include G

theorem rows_large : D ≤ B := by
  have hk := G.denominator
  rw [G.rows, Nat.le_div_iff_mul_le (by omega : 0 < K), Nat.mul_comm]
  exact G.size

theorem count_pos : 0 < R := by
  change 1 ≤ R
  rw [G.count, Nat.le_div_iff_mul_le G.modulus, Nat.one_mul]
  exact G.rows_large

theorem width : 6 * B ≤ S := by
  have h := Nat.mul_le_mul_right B G.denominator
  apply Nat.le_trans h
  rw [G.rows]
  exact Nat.mul_div_le _ _

/-- The selected part of each row fits strictly below its upper endpoint. -/
theorem row_bounds (hr : r ∈ row D S B R Z i) :
    Z + i*S + 3*B ≤ D*r ∧ D*r < Z + i*S + 4*B := by
  have h := ceil_bounds G.modulus (Z + i*S + 3*B)
  have hR : D*R ≤ B := by rw [G.count]; exact Nat.mul_div_le _ _
  obtain ⟨t, ht, heq⟩ := List.mem_range'.mp hr
  have hle := Nat.mul_le_mul_left D ht
  rw [Nat.mul_succ] at hle
  rw [heq, Nat.one_mul, Nat.mul_add]
  unfold rowStart
  omega

/-- Every i in the indicated range provides a run of R consecutive
admissible heights, starting at the explicit ceiling. -/
theorem consecutive (Z i : Nat) (hi : 2*B ≤ i) (hi' : i < 3*B) :
    ∀ t : Nat, t < R →
      rowStart D S B Z i + t ∈ selected D S B R Z ∧
      Z + i*S + 3*B ≤ D * (rowStart D S B Z i + t) ∧
      D * (rowStart D S B Z i + t) ≤ Z + i*S + 4*B := by
  intro t ht
  have hr : rowStart D S B Z i + t ∈ row D S B R Z i := mem_row.mpr (by omega)
  obtain ⟨lo, high⟩ := G.row_bounds hr
  exact ⟨mem_selected.mpr ⟨i, hi, hi', hr⟩, lo, Nat.le_of_lt high⟩

theorem row_order (hij : i < j) (hr : r ∈ row D S B R Z i) (hs : s ∈ row D S B R Z j) :
    r < s := by
  have h1 := (G.row_bounds hr).2
  have h2 := (G.row_bounds hs).1
  have hwidth := G.width
  have hle := Nat.mul_le_mul_right S hij
  rw [Nat.succ_mul] at hle
  exact Nat.lt_of_mul_lt_mul_left (a := D) (by omega)

theorem disjoint (hne : i ≠ j) (hr : r ∈ row D S B R Z i) : r ∉ row D S B R Z j := by
  intro hs
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Nat.lt_irrefl _ (G.row_order h hr hs)
  · exact Nat.lt_irrefl _ (G.row_order h hs hr)

theorem nodup_selected (Z : Nat) : (selected D S B R Z).Nodup := by
  rw [selected, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun _ _ => List.nodup_range' 1, ?_⟩
  have h : (List.range' (2*B) B).Nodup := List.nodup_range' 1
  apply List.Pairwise.imp _ h
  intro i j hne r hr s hs heq
  subst s
  exact G.disjoint hne hr hs

theorem inside (hr : r ∈ selected D S B R Z) : r ∈ interval D S B Z := by
  obtain ⟨i, hi, hi', hit⟩ := mem_selected.mp hr
  obtain ⟨lo, high⟩ := G.row_bounds hit
  have h1 := Nat.mul_le_mul_right S hi
  have h2 := Nat.mul_le_mul_right S hi'
  rw [Nat.succ_mul] at h2
  have := G.width
  exact (mem_interval G.modulus).mpr (by omega)

end Grid

/- Count a duplicate-free list inside an arbitrary cover by striking off
one copy of its head. The cover itself need not be duplicate-free. -/
private theorem length_le_cover {xs ys : List Nat} (hx : xs.Nodup)
    (cover : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hx
    have hay := cover a (List.mem_cons.mpr (.inl rfl))
    have hle : xs.length ≤ (ys.erase a).length := by
      apply ih htail
      intro x hxs
      have hne : x ≠ a := fun h => ha (h ▸ hxs)
      exact (List.mem_erase_of_ne hne).mpr (cover x (List.mem_cons.mpr (.inr hxs)))
    have := List.length_pos_of_mem hay
    rw [List.length_erase_of_mem hay] at hle
    rw [List.length_cons]
    omega

private theorem twice_floor {a b c : Nat} (hb : 0 < b) (he : c = a / b) (hc : 0 < c) :
    a ≤ 2 * b * c := by
  have h := Nat.div_add_mod a b
  rw [← he] at h
  have hm := Nat.mod_lt a hb
  have hle := Nat.le_mul_of_pos_right b hc
  rw [Nat.mul_assoc]
  omega

namespace Grid

variable (G : Grid D K S B R)

include G

/-- All chosen heights are distinct. Their count is at least a fraction
1/(4K) of the full interval, uniformly in its translation Z. -/
theorem fraction (Z : Nat) :
    B*R ≤ (interval D S B Z).length ∧ (interval D S B Z).length ≤ 4*K*(B*R) := by
  constructor
  · have hle := length_le_cover (G.nodup_selected Z)
      (ys := interval D S B Z) (fun _ hr => G.inside hr)
    rwa [length_selected] at hle
  have hD := G.modulus
  have hK := G.denominator
  have hB := G.rows_large
  have hS := twice_floor (by omega : 0 < K) G.rows (by omega)
  have hR := twice_floor hD G.count G.count_pos
  have harea : B*S ≤ D*(4*K*(B*R)) := by
    calc
      _ ≤ B * (2*K*B) := Nat.mul_le_mul_left B hS
      _ ≤ B * (2*K*(2*D*R)) := Nat.mul_le_mul_left B (Nat.mul_le_mul_left (2*K) hR)
      _ = _ := by rw [show 4 = 2*2 by decide]; ac_rfl
  have hlo := (ceil_bounds hD (Z + 2*B*S)).1
  have hhi := (ceil_bounds hD (Z + 3*B*S)).2
  have hspan : 3*B*S = 2*B*S + B*S := by rw [Nat.mul_assoc 3, Nat.mul_assoc 2]; omega
  have hlen : D * (interval D S B Z).length < D * (4*K*(B*R)+1) := by
    unfold interval
    rw [List.length_range', Nat.mul_sub, Nat.mul_succ]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlen)

/-- The selected count has order S² with explicit constants. This allows
an exception estimate expressed in S to be used before taking either floor. -/
theorem square_bounds : K*K*D*(B*R) ≤ S*S ∧ S*S ≤ 8*K*K*D*(B*R) := by
  have hD := G.modulus
  have hK := G.denominator
  have hB := G.rows_large
  have hS := twice_floor (by omega : 0 < K) G.rows (by omega)
  have hR := twice_floor hD G.count G.count_pos
  have hKB : K*B ≤ S := by rw [G.rows]; exact Nat.mul_div_le _ _
  have hDR : D*R ≤ B := by rw [G.count]; exact Nat.mul_div_le _ _
  constructor
  · calc
      _ = (K*B)*(K*(D*R)) := by ac_rfl
      _ ≤ S*S := Nat.mul_le_mul hKB (Nat.le_trans (Nat.mul_le_mul_left K hDR) hKB)
  · calc
      _ ≤ (2*K*B)*(2*K*(2*D*R)) :=
        Nat.mul_le_mul hS (Nat.le_trans hS (Nat.mul_le_mul_left (2*K) hR))
      _ = _ := by rw [show 8 = 2*2*2 by decide]; ac_rfl

theorem small_of_square {n : Nat} (h : 8*K*K*D*n < S*S) : n < B*R :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h G.square_bounds.2)

theorem small_of_fraction {n : Nat} (h : 4*K*n < (interval D S B Z).length) : n < B*R :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h (G.fraction Z).2)

/-- Coordinates ready for the outer transfer estimate. -/
theorem coordinates (hr : r ∈ selected D S B R Z) :
    ∃ i x : Nat, 2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*r = Z + i*S + x := by
  obtain ⟨i, hi, hi', hit⟩ := mem_selected.mp hr
  obtain ⟨lo, high⟩ := G.row_bounds hit
  exact ⟨i, D*r - (Z + i*S), hi, hi', by omega, by omega, by omega⟩

/-- A list with fewer than B*R entries misses at least one selected height. -/
theorem avoid_list (Z : Nat) (exceptions : List Nat) (small : exceptions.length < B*R) :
    ∃ r : Nat, r ∈ selected D S B R Z ∧ r ∉ exceptions := by
  apply Classical.byContradiction
  intro hall
  have cover (r : Nat) (hr : r ∈ selected D S B R Z) : r ∈ exceptions :=
    Classical.byContradiction (fun hn => hall ⟨r, hr, hn⟩)
  have hle := length_le_cover (G.nodup_selected Z) cover
  rw [length_selected] at hle
  omega

/-- An exceptional predicate may be a union of any number of conditions.
Its finite cover only needs to be valid on the actual height interval. -/
theorem avoid (Z : Nat) {Bad : Nat → Prop} (exceptions : List Nat)
    (cover : ∀ r, r ∈ interval D S B Z → Bad r → r ∈ exceptions)
    (small : exceptions.length < B*R) :
    ∃ r i x : Nat, r ∈ selected D S B R Z ∧ r ∈ interval D S B Z ∧
      2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*r = Z + i*S + x ∧ ¬ Bad r := by
  obtain ⟨r, hr, hout⟩ := G.avoid_list Z exceptions small
  obtain ⟨i, x, hi, hi', hx, hx', heq⟩ := G.coordinates hr
  have hI := G.inside hr
  exact ⟨r, i, x, hr, hI, hi, hi', hx, hx', heq, fun h => hout (cover r hI h)⟩

/-- Overlapping lists can be charged by the sum of their lengths. -/
theorem avoid_union (Z : Nat) (covers : List (List Nat))
    (small : (covers.map List.length).sum < B*R) :
    ∃ r i x : Nat, r ∈ selected D S B R Z ∧ r ∈ interval D S B Z ∧
      2*B ≤ i ∧ i < 3*B ∧ 3*B ≤ x ∧ x ≤ 4*B ∧ D*r = Z + i*S + x ∧
      ∀ c ∈ covers, r ∉ c := by
  obtain ⟨r, hr, hout⟩ := G.avoid_list Z covers.flatten (by rw [List.length_flatten]; exact small)
  obtain ⟨i, x, hi, hi', hx, hx', heq⟩ := G.coordinates hr
  exact ⟨r, i, x, hr, G.inside hr, hi, hi', hx, hx', heq,
    fun c hc h => hout (List.mem_flatten.mpr ⟨c, hc, h⟩)⟩

end Grid

end Classification.General.HeightRows

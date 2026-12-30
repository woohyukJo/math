import Classification.General.Digits

/-!
Sparse b-adic approximants have terminating subsequential limits. All
positions and error bounds are integers on the original record grids.
The diagonal argument allows a countable family of clocks, with separate
depth sequences and separate cutoffs for each clock and each resolution.
-/

namespace Classification.General.TerminatingLimit

def Eventually (P : Nat → Prop) := ∃ N, ∀ n ≥ N, P n
def Often (P : Nat → Prop) := ∀ N, ∃ n ≥ N, P n
def Increasing (σ : Nat → Nat) := ∀ i j, i < j → σ i < σ j
def Deep (H : Nat → Nat) := ∀ k, Eventually (fun n => k ≤ H n)

theorem Increasing.index {σ : Nat → Nat} (inc : Increasing σ) (n : Nat) : n ≤ σ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (inc _ _ (Nat.lt_succ_self n))

theorem Eventually.subseq {P : Nat → Prop} {σ : Nat → Nat} (h : Eventually P)
    (inc : Increasing σ) : Eventually fun n => P (σ n) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => hN _ (Nat.le_trans hn (inc.index n))⟩

theorem Eventually.and {P Q : Nat → Prop} (p : Eventually P) (q : Eventually Q) :
    Eventually fun n => P n ∧ Q n := by
  obtain ⟨i, hi⟩ := p
  obtain ⟨j, hj⟩ := q
  exact ⟨max i j, fun n hn => ⟨hi n (by omega), hj n (by omega)⟩⟩

theorem Eventually.imp {P Q : Nat → Prop} (p : Eventually P) (h : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨i, hi⟩ := p
  exact ⟨i, fun n hn => h n (hi n hn)⟩

/-- Infinite pigeonhole on an arbitrary unbounded set of indices. -/
theorem pigeonhole {S : Nat → Prop} {f : Nat → Nat} {M : Nat} (hs : Often S)
    (bound : Eventually fun n => S n → f n ≤ M) :
    ∃ a, Often (fun n => S n ∧ f n = a) := by
  induction M with
  | zero =>
    obtain ⟨N, hN⟩ := bound
    refine ⟨0, ?_⟩
    intro k
    obtain ⟨n, hn, sn⟩ := hs (max N k)
    exact ⟨n, by omega, sn, Nat.eq_zero_of_le_zero (hN n (by omega) sn)⟩
  | succ m ih =>
    by_cases last : Often (fun n => S n ∧ f n = m+1)
    · exact ⟨m+1, last⟩
    · unfold Often at last
      obtain ⟨k, hk⟩ := Classical.not_forall.mp last
      obtain ⟨N, hN⟩ := bound
      apply ih
      refine ⟨max k N, ?_⟩
      intro n hn sn
      have up := hN n (by omega) sn
      have ne : f n ≠ m+1 := fun eq => hk ⟨n, by omega, sn, eq⟩
      omega

private structure Pool where
  mem : Nat → Prop
  large : Often mem

private def Pool.Sub (t s : Pool) := ∀ n, t.mem n → s.mem n
private def Pool.Fixed (s : Pool) (f : Nat → Nat) := ∃ a, ∀ n, s.mem n → f n = a
private def full : Pool := ⟨fun _ => True, fun N => ⟨N, Nat.le_refl _, trivial⟩⟩

private theorem Pool.Fixed.restrict {s t : Pool} {f : Nat → Nat}
    (fixed : s.Fixed f) (sub : t.Sub s) : t.Fixed f := by
  obtain ⟨a, ha⟩ := fixed
  exact ⟨a, fun n hn => ha n (sub n hn)⟩

private theorem fix_many {F : Nat → Nat → Nat}
    (bounds : ∀ i, ∃ M, Eventually fun n => F i n ≤ M) (s : Pool) (m : Nat) :
    ∃ t : Pool, t.Sub s ∧ ∀ i < m, t.Fixed (F i) := by
  induction m with
  | zero => exact ⟨s, fun _ hn => hn, by intro i hi; omega⟩
  | succ m ih =>
    obtain ⟨t, sub, fixed⟩ := ih
    obtain ⟨M, hM⟩ := bounds m
    obtain ⟨v, large⟩ := pigeonhole (f := F m) t.large (hM.imp (fun _ le _ => le))
    let u : Pool := ⟨_, large⟩
    have lower : u.Sub t := fun _ hn => hn.1
    refine ⟨u, fun n hn => sub n (lower n hn), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact (fixed i lt).restrict lower
    · exact ⟨v, fun _ hn => hn.2⟩

private theorem fix_rectangle {F : Nat → Nat → Nat → Nat}
    (bounds : ∀ i j, ∃ M, Eventually fun n => F i j n ≤ M) (s : Pool) (m k : Nat) :
    ∃ t : Pool, t.Sub s ∧ ∀ i < m, ∀ j < k, t.Fixed (F i j) := by
  induction m with
  | zero => exact ⟨s, fun _ hn => hn, by intro i hi; omega⟩
  | succ m ih =>
    obtain ⟨t, sub, old⟩ := ih
    obtain ⟨u, lower, fresh⟩ := fix_many (bounds m) t k
    refine ⟨u, fun n hn => sub n (lower n hn), ?_⟩
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact (old i lt j hj).restrict lower
    · exact fresh j hj

private def diagonalIndices (next : Nat → Nat → Nat) : Nat → Nat
  | 0 => next 0 0
  | n+1 => next (n+1) (diagonalIndices next n+1)

/-- One common subsequence for double-indexed eventually bounded values.
    It can be chosen so every entry (i,j) is already fixed from max i j on. -/
theorem diagonal₂ {F : Nat → Nat → Nat → Nat}
    (bounds : ∀ i j, ∃ M, Eventually fun n => F i j n ≤ M) :
    ∃ σ, Increasing σ ∧ ∀ i j, ∃ a, ∀ n ≥ max i j, F i j (σ n) = a := by
  let thin (m : Nat) (s : Pool) := Classical.choose (fix_rectangle bounds s m m)
  let pools := Nat.rec (motive := fun _ => Pool) full (fun n s => thin (n+1) s)
  have link : ∀ n, (pools (n+1)).Sub (pools n) ∧
      ∀ i < n+1, ∀ j < n+1, (pools (n+1)).Fixed (F i j) :=
    fun n => Classical.choose_spec (fix_rectangle bounds (pools n) (n+1) (n+1))
  have nested : ∀ i j, i ≤ j → (pools j).Sub (pools i) := by
    intro i j le
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact fun _ hn => hn
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact fun n hn => ih (by omega) n ((link j).1 n hn)
      · exact fun _ hn => hn
  let next (k N : Nat) := Classical.choose ((pools (k+1)).large N)
  let σ := diagonalIndices next
  have step (i : Nat) : σ i < σ (i+1) :=
    (Classical.choose_spec ((pools (i+2)).large (σ i+1))).1
  have chosen (i : Nat) : (pools (i+1)).mem (σ i) := by
    cases i with
    | zero => exact (Classical.choose_spec ((pools 1).large 0)).2
    | succ i => exact (Classical.choose_spec ((pools (i+2)).large (σ i+1))).2
  refine ⟨σ, ?_, ?_⟩
  · intro i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
      · exact Nat.lt_trans (ih l) (step j)
      · exact step i
  · intro i j
    obtain ⟨a, ha⟩ := (link (max i j)).2 i (by omega) j (by omega)
    exact ⟨a, fun n hn => ha _ (nested _ _ (Nat.succ_le_succ hn) _ (chosen n))⟩

theorem diagonal {F : Nat → Nat → Nat}
    (bounds : ∀ i, ∃ M, Eventually fun n => F i n ≤ M) :
    ∃ σ, Increasing σ ∧ ∀ i, ∃ a, ∀ n ≥ i, F i (σ n) = a := by
  obtain ⟨σ, inc, fixed⟩ := diagonal₂ (F := fun i _ => F i) (fun i _ => bounds i)
  exact ⟨σ, inc, fun i => by simpa using fixed i 0⟩

theorem constant_subsequence {f : Nat → Nat} {M : Nat} (bound : Eventually fun n => f n ≤ M) :
    ∃ σ, Increasing σ ∧ ∃ a, ∀ n, f (σ n) = a := by
  obtain ⟨σ, inc, fixed⟩ := diagonal (F := fun _ => f) (fun _ => ⟨M, bound⟩)
  obtain ⟨a, ha⟩ := fixed 0
  exact ⟨σ, inc, a, fun n => ha n (Nat.zero_le _)⟩

/-- Natural distance in Lean core, in units of the finest grid. -/
def dist (x y : Nat) := (x-y) + (y-x)

theorem dist_le_iff {x y r : Nat} : dist x y ≤ r ↔ x ≤ y+r ∧ y ≤ x+r := by
  unfold dist
  omega

theorem dist_eq_abs (x y : Nat) : dist x y = ((x : Int)-y).natAbs := by
  unfold dist
  omega

theorem dist_mul (x y k : Nat) : dist (x*k) (y*k) = dist x y*k := by
  rw [dist, dist, Nat.add_mul, Nat.sub_mul, Nat.sub_mul]

theorem dist_shift {x y a : Nat} (t : Nat) (eq : a+y = x) :
    dist t a ≤ dist t x + y := by
  unfold dist
  omega

def Sparse (b k K a : Nat) := a ≤ b^k ∧ digits b a ≤ K

def Approx (b K C : Nat) (H t : Nat → Nat) :=
  ∀ k, Eventually fun n => ∃ a, Sparse b k K a ∧
    dist (t n) (a*b^(H n-k)) ≤ C*b^(H n-k)

def Converges (b : Nat) (H t : Nat → Nat) (d p : Nat) :=
  ∀ k, Eventually fun n => dist (t n) (p*b^(H n-d)) ≤ b^(H n-k)

private theorem least {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases below : ∃ m < n, P m
    · obtain ⟨m, hm, ok⟩ := below
      exact ih m hm ok
    · exact ⟨n, hn, fun m ok => Nat.le_of_not_gt fun lt => below ⟨m, lt, ok⟩⟩

/-- A closest allowed finest-grid approximation works simultaneously for
    all resolutions, even when their eventual cutoffs are unrelated. -/
theorem nearest_exists (b h K t : Nat) :
    ∃ x, Sparse b h K x ∧ ∀ y, Sparse b h K y → dist t x ≤ dist t y := by
  have zero : Sparse b h K 0 := ⟨Nat.zero_le _, by rw [digits_zero]; exact Nat.zero_le _⟩
  let P (m : Nat) := ∃ x, Sparse b h K x ∧ dist t x = m
  obtain ⟨m, ⟨x, hx, eq⟩, low⟩ := least (P := P) ⟨_, 0, zero, rfl⟩
  exact ⟨x, hx, fun y hy => eq.symm ▸ low _ ⟨y, hy, rfl⟩⟩

noncomputable def nearest (b h K t : Nat) := Classical.choose (nearest_exists b h K t)

theorem nearest_sparse (b h K t : Nat) : Sparse b h K (nearest b h K t) :=
  (Classical.choose_spec (nearest_exists b h K t)).1

variable {b K C d e h k a x : Nat} {H t X p : Nat → Nat}

theorem Approx.nearest_error (approx : Approx b K C H t) (hb : 2 ≤ b) (deep : Deep H)
    (k : Nat) : Eventually fun n =>
    dist (t n) (nearest b (H n) K (t n)) ≤ C*b^(H n-k) := by
  apply ((deep k).and (approx k)).imp
  rintro n ⟨hk, a, ⟨ha, hd⟩, err⟩
  have fit : Sparse b (H n) K (a*b^(H n-k)) := by
    constructor
    · have le := Nat.mul_le_mul_right (b^(H n-k)) ha
      rw [Nat.mul_comm (b^k), Nat.pow_sub_mul_pow _ hk] at le
      exact le
    · rw [digits_shift hb]
      exact hd
  exact Nat.le_trans ((Classical.choose_spec (nearest_exists b (H n) K (t n))).2 _ fit) err

theorem digits_split (hb : 2 ≤ b) (x k : Nat) :
    digits b x = digits b (x/b^k) + digits b (x%b^k) := by
  have eq := digits_prefix hb (x/b^k) k _ (Nat.mod_lt x (Nat.pow_pos (by omega)))
  rwa [Nat.mul_comm, Nat.div_add_mod] at eq

theorem digits_zero_iff (hb : 2 ≤ b) (x : Nat) : digits b x = 0 ↔ x = 0 := by
  refine ⟨?_, fun eq => eq ▸ digits_zero b⟩
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases h : x = 0
    · exact h
    · rw [digits_eq hb] at hx
      have zero := ih (x/b) (Nat.div_lt_self (by omega) hb) (by omega)
      have eq := Nat.div_add_mod x b
      rw [zero, Nat.mul_zero] at eq
      omega

def leading (b h k x : Nat) := x/b^(h-k)

theorem Sparse.leading (s : Sparse b h K x) (hb : 2 ≤ b) (hk : k ≤ h) :
    Sparse b k K (TerminatingLimit.leading b h k x) := by
  unfold TerminatingLimit.leading
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < b) (n := h-k))
    rw [Nat.mul_comm (b^k), Nat.pow_sub_mul_pow _ hk]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) s.1
  · have eq := digits_split hb x (h-k)
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_of_eq eq.symm) s.2)

def Stable (b : Nat) (H X p : Nat → Nat) :=
  ∀ k, Eventually fun n => leading b (H n) k (X n) = p k

theorem Stable.sparse (stable : Stable b H X p) (hb : 2 ≤ b) (deep : Deep H)
    (fit : ∀ n, Sparse b (H n) K (X n)) (k : Nat) : Sparse b k K (p k) := by
  obtain ⟨N, hN⟩ := (deep k).and (stable k)
  obtain ⟨hk, eq⟩ := hN N (Nat.le_refl _)
  rw [← eq]
  exact (fit N).leading hb hk

theorem Stable.consistent (stable : Stable b H X p) (deep : Deep H) (le : d ≤ e) :
    p e / b^(e-d) = p d := by
  obtain ⟨N, hN⟩ := (deep e).and ((stable d).and (stable e))
  obtain ⟨he, hd, heq⟩ := hN N (Nat.le_refl _)
  rw [← heq, ← hd, leading, leading, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show H N-e+(e-d) = H N-d by omega]

theorem Stable.monotone (stable : Stable b H X p) (hb : 2 ≤ b) (deep : Deep H)
    (le : d ≤ e) : digits b (p d) ≤ digits b (p e) := by
  have eq := digits_split hb (p e) (e-d)
  rw [stable.consistent deep le] at eq
  omega

/-- Once the nondecreasing digit budget reaches a recurring value,
    every digit added at a later resolution must be zero. -/
theorem Stable.terminates (stable : Stable b H X p) (hb : 2 ≤ b) (deep : Deep H)
    (fit : ∀ n, Sparse b (H n) K (X n)) :
    ∃ d, Sparse b d K (p d) ∧ ∀ e ≥ d, p e = p d * b^(e-d) := by
  have sparse := stable.sparse hb deep fit
  obtain ⟨v, recur⟩ := pigeonhole (S := fun _ => True) (f := fun n => digits b (p n))
    (M := K) (fun N => ⟨N, Nat.le_refl _, trivial⟩) ⟨0, fun n _ _ => (sparse n).2⟩
  obtain ⟨d, _, _, fixed⟩ := recur 0
  refine ⟨d, sparse d, ?_⟩
  intro e he
  obtain ⟨m, hm, _, same⟩ := recur e
  have up := stable.monotone hb deep hm
  have eq := digits_split hb (p e) (e-d)
  rw [stable.consistent deep he] at eq
  have zero := (digits_zero_iff hb (p e % b^(e-d))).mp (by omega)
  have split := Nat.div_add_mod (p e) (b^(e-d))
  rw [zero, Nat.add_zero, stable.consistent deep he, Nat.mul_comm] at split
  exact split.symm

theorem Deep.subseq {σ : Nat → Nat} (deep : Deep H) (inc : Increasing σ) :
    Deep (H ∘ σ) := fun k => (deep k).subseq inc

theorem Converges.subseq {σ : Nat → Nat} (lim : Converges b H t d a) (inc : Increasing σ) :
    Converges b (H ∘ σ) (t ∘ σ) d a := fun k => (lim k).subseq inc

/-- The representation is unique up to terminal zero digits. -/
theorem Converges.unique {q : Nat} (lim : Converges b H t d a)
    (other : Converges b H t e q) (hb : 2 ≤ b) (deep : Deep H) :
    a*b^e = q*b^d := by
  let k := d+e+2
  obtain ⟨N, hN⟩ := (deep k).and ((lim k).and (other k))
  obtain ⟨depth, u, v⟩ := hN N (Nat.le_refl _)
  have near : dist (a*b^(H N-d)) (q*b^(H N-e)) ≤ 2*b^(H N-k) := by
    rw [dist_le_iff] at u v ⊢
    constructor <;> omega
  have hd : H N-d = e+(2+(H N-k)) := by unfold k at *; omega
  have he : H N-e = d+(2+(H N-k)) := by unfold k at *; omega
  rw [hd, he, Nat.pow_add b e, Nat.pow_add b d, Nat.pow_add b 2,
    ← Nat.mul_assoc a, ← Nat.mul_assoc q, dist_mul, ← Nat.mul_assoc] at near
  have upper := Nat.le_of_mul_le_mul_right near (Nat.pow_pos (by omega))
  apply Nat.le_antisymm
  all_goals
    apply Nat.le_of_not_gt
    intro bad
    have lower : 1 ≤ dist (a*b^e) (q*b^d) := by unfold dist; omega
    have le := Nat.le_trans (Nat.mul_le_mul_right _ lower) upper
    rw [Nat.one_mul] at le
    exact Nat.not_le_of_gt (pow_grows hb 2) le

/-- At resolution e the discarded suffix costs less than one e-cell.
    Choosing e at least C levels beyond k absorbs that cell and the
    permitted C-cell displacement into a single k-cell. -/
theorem Stable.limit (stable : Stable b H X p) (hb : 2 ≤ b) (deep : Deep H)
    (fit : ∀ n, Sparse b (H n) K (X n))
    (near : ∀ k, Eventually fun n => dist (t n) (X n) ≤ C*b^(H n-k)) :
    ∃ d a, Sparse b d K a ∧ Converges b H t d a := by
  obtain ⟨d, sparse, tail⟩ := stable.terminates hb deep fit
  refine ⟨d, p d, sparse, ?_⟩
  intro k
  let e := d+k+C
  have de : d ≤ e := by unfold e; omega
  have ke : k ≤ e := by unfold e; omega
  have bp : 0 < b := by omega
  have small : C+1 ≤ b^(e-k) :=
    Nat.le_trans (pow_grows hb C) (Nat.pow_le_pow_right bp (by unfold e; omega))
  apply ((deep e).and ((stable e).and (near e))).imp
  rintro n ⟨hn, fixed, err⟩
  unfold leading at fixed
  have split := Nat.div_add_mod (X n) (b^(H n-e))
  rw [fixed, tail e de, Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_add,
    show e-d+(H n-e) = H n-d by omega] at split
  have rem := Nat.mod_lt (X n) (Nat.pow_pos bp (n := H n-e))
  have room := Nat.mul_le_mul_right (b^(H n-e)) small
  rw [Nat.succ_mul, ← Nat.pow_add, show e-k+(H n-e) = H n-k by omega] at room
  exact Nat.le_trans (dist_shift _ split) (Nat.le_trans
    (Nat.add_le_add err (Nat.le_of_lt rem)) room)

/-- The clocks can have different error constants, digit budgets, and
    sampling depths. All clocks use the same strictly increasing indices. -/
theorem simultaneous {K C : Nat → Nat} {H t : Nat → Nat → Nat}
    (hb : 2 ≤ b) (deep : ∀ i, Deep (H i))
    (approx : ∀ i, Approx b (K i) (C i) (H i) (t i)) :
    ∃ σ, Increasing σ ∧ ∀ i, ∃ d a, Sparse b d (K i) a ∧
      Converges b (H i ∘ σ) (t i ∘ σ) d a := by
  let x (i n : Nat) := nearest b (H i n) (K i) (t i n)
  have sparse (i n : Nat) : Sparse b (H i n) (K i) (x i n) := nearest_sparse _ _ _ _
  let F (i k n : Nat) := leading b (H i n) k (x i n)
  have bounds : ∀ i k, ∃ M, Eventually fun n => F i k n ≤ M := by
    intro i k
    exact ⟨b^k, (deep i k).imp fun n hn => ((sparse i n).leading hb hn).1⟩
  obtain ⟨σ, inc, fixed⟩ := diagonal₂ bounds
  refine ⟨σ, inc, ?_⟩
  intro i
  let p (k : Nat) := Classical.choose (fixed i k)
  have stable : Stable b (H i ∘ σ) (x i ∘ σ) p :=
    fun k => ⟨max i k, Classical.choose_spec (fixed i k)⟩
  exact stable.limit (C := C i) hb ((deep i).subseq inc) (fun n => sparse i (σ n))
    (fun k => ((approx i).nearest_error hb (deep i) k).subseq inc)

theorem common_depth {K C : Nat → Nat} {t : Nat → Nat → Nat}
    (hb : 2 ≤ b) (deep : Deep H)
    (approx : ∀ i, Approx b (K i) (C i) H (t i)) :
    ∃ σ, Increasing σ ∧ ∀ i, ∃ d a, Sparse b d (K i) a ∧
      Converges b (H ∘ σ) (t i ∘ σ) d a :=
  simultaneous (H := fun _ => H) hb (fun _ => deep) approx

/-- One-clock version. The argument also covers C = 0 and does not
    require a pointwise upper bound on t beyond the eventual approximations. -/
theorem extract (hb : 2 ≤ b) (deep : Deep H) (approx : Approx b K C H t) :
    ∃ σ, Increasing σ ∧ ∃ d a, Sparse b d K a ∧ Converges b (H ∘ σ) (t ∘ σ) d a := by
  obtain ⟨σ, inc, lim⟩ := common_depth (K := fun _ => K) (C := fun _ => C)
    (t := fun _ => t) hb deep (fun _ => approx)
  exact ⟨σ, inc, lim 0⟩

end Classification.General.TerminatingLimit

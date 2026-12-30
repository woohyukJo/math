import Classification.General.MassSlackBound

/-!
Transfer a small error in position to a small error in normalized mass.
The largest single digit probability is strictly smaller than one. Its
powers uniformly bound the masses of cells at arbitrary refinements.
-/

namespace Classification.General.Mass.Slack

def Eventually (P : Nat → Prop) := ∃ N, ∀ n, N ≤ n → P n

def Vanishing (a b unit : Nat → Nat) :=
  ∀ m : Nat, Eventually fun n => m * (a n - b n) ≤ unit n

theorem Eventually.and {P Q : Nat → Prop} (p : Eventually P) (q : Eventually Q) :
    Eventually fun n => P n ∧ Q n := by
  obtain ⟨i, pi⟩ := p
  obtain ⟨j, qj⟩ := q
  exact ⟨max i j, fun n hn => ⟨pi n (by omega), qj n (by omega)⟩⟩

theorem Eventually.imp {P Q : Nat → Prop} (p : Eventually P) (h : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨i, pi⟩ := p
  exact ⟨i, fun n hn => h n (pi n hn)⟩

theorem Vanishing.within {a b unit : Nat → Nat} (h : Vanishing a b unit) :
    Eventually fun n => Within (a n) (b n) (unit n) :=
  h scale

variable {z : Weight} {r : Request} {b a d i k m : Nat}

/-- A digit cylinder, including its right endpoint. -/
theorem by_digit (hz : z.Valid) (ha : a < b) (hi : i ≤ b^d) :
    cumulative z b (d+1) (a*b^d+i) =
      before z b a * (geom z b)^d + digit z b a * cumulative z b d i := by
  have hb : 0 < b := by omega
  have hp : 0 < b^d := Nat.pow_pos hb
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  · rw [cumulative, Nat.add_comm (a*b^d), Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt lt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  · rw [eq, ← Nat.succ_mul, cumulative, Nat.mul_div_left _ hp, Nat.mul_mod_left,
      cumulative_zero, cumulative_top z hb, before_succ hz ha, Nat.add_mul,
      Nat.mul_zero, Nat.add_zero]

/-- The maximal digit weight, before dividing by geom z b. -/
def peak (z : Weight) (b : Nat) := z.q^(b-1)

theorem peak_lt (hz : z.Valid) (hb : 1 < b) : peak z b < geom z b := by
  have bp : 0 < b := by omega
  have lt := cumulative_strict hz bp hb (d := 1) (by simp)
  rw [cumulative_first, cumulative_first, before_all, before_succ hz bp,
    before_zero, Nat.zero_add] at lt
  simpa [digit, scaled, peak] using lt

theorem cell_upper (hz : z.Valid) (hb : 0 < b) (hi : i < b^d) :
    cumulative z b d (i+1) ≤ cumulative z b d i + (peak z b)^d := by
  induction d generalizing i with
  | zero => simp [cumulative]
  | succ d ih =>
    have hp : 0 < b^d := Nat.pow_pos hb
    have ha : i / b^d < b := by
      rw [Nat.pow_succ'] at hi
      exact (Nat.div_lt_iff_lt_mul hp).mpr hi
    have rem := Nat.mod_lt i hp
    have hmax : digit z b (i/b^d) ≤ peak z b := by
      have upper := scaled_antitone hz (Nat.zero_le _) (by omega : i/b^d ≤ b-1)
      simpa [digit, peak, scaled] using upper
    have hinc := Nat.mul_le_mul_left (digit z b (i/b^d)) (ih rem)
    rw [Nat.mul_add] at hinc
    have hlast := Nat.mul_le_mul_right ((peak z b)^d) hmax
    have eq : i / b^d * b^d + i % b^d = i := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [← eq, Nat.add_assoc, by_digit hz ha rem, by_digit hz ha (Nat.le_of_lt rem),
      Nat.pow_succ' (m := peak z b), Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans hinc (Nat.add_le_add_left hlast _)) _

/-- Elementary geometric decay, with no logarithms or real arithmetic. -/
theorem decay {p q : Nat} (hp : 0 < p) (hlt : p < q) (m : Nat) :
    ∃ d, m * p^d ≤ q^d := by
  have h : ∀ d, (p+d) * p^d ≤ p * q^d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        (p+(d+1)) * p^(d+1) = (p+d) * p^d * p + p^d*p := by
          rw [← Nat.add_assoc, Nat.succ_mul, Nat.pow_succ, Nat.mul_assoc]
        _ ≤ p * q^d * p + q^d*p := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt hlt) _))
        _ = p * q^d * (p+1) := by rw [Nat.mul_succ, Nat.mul_comm (q^d) p]
        _ ≤ p * q^(d+1) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ hlt
  refine ⟨p*m, Nat.le_of_mul_le_mul_left ?_ hp⟩
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ p)) (h _)

/-- One coarse cell of error, measured on any finer grid. -/
theorem nearby (hz : z.Valid) (hb : 0 < b) (hi : i < b^d)
    (small : m * (peak z b)^d ≤ (geom z b)^d) {y : Nat}
    (hy : y ≤ (i+1)*b^k) :
    m * (cumulative z b (d+k) y - cumulative z b (d+k) (i*b^k)) ≤
      (geom z b)^(d+k) := by
  have htop : (i+1)*b^k ≤ b^(d+k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hi
  have le := cumulative_mono hz hb hy htop
  rw [cumulative_refine z hb hi] at le
  have inc := Nat.mul_le_mul_right ((geom z b)^k) (cell_upper hz hb hi)
  rw [Nat.add_mul] at inc
  rw [cumulative_refine z hb (Nat.le_of_lt hi), Nat.pow_add]
  have diff : cumulative z b (d+k) y - cumulative z b d i * (geom z b)^k ≤
      peak z b ^ d * geom z b ^ k := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.add_comm (peak z b ^ d * _)]
    exact Nat.le_trans le inc
  exact Nat.le_trans (Nat.mul_le_mul_left _ diff)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ small)

/-- At every fixed number of extra digits, the initial excess eventually
    fits in one cell. An exact upper bound needs no minimum grid depth. -/
def Near (r : Request) (x : Nat) (depth y : Nat → Nat) :=
  ∀ m, Eventually fun n =>
    y n ≤ lift r (depth n) x ∨
    (m ≤ depth n ∧ y n ≤ lift r (depth n) x + r.b^(depth n-m))

theorem Near.entry {x : Nat} {depth y : Nat → Nat} (h : Near r x depth y)
    (hr : r.Valid) (hz : z.Valid) (hx : x < r.b^8) :
    Vanishing (fun n => mass r z (depth n) (y n))
      (fun n => mass r z (depth n) (lift r (depth n) x))
      (fun n => total r z (depth n)) := by
  intro m
  have hb := hr.base
  have base := hr.1
  have ratio := peak_lt hz (by omega : 1 < r.b)
  obtain ⟨a, small⟩ := decay (Nat.pow_pos hz.qpos) ratio m
  apply (h a).imp
  intro n hn
  rcases hn with exactBound | ⟨hd, hy⟩
  · have htop : lift r (depth n) x ≤ r.b^(8+depth n) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hx)
    have le := cumulative_mono hz hb exactBound htop
    simp only [mass, Nat.sub_eq_zero_of_le le, Nat.mul_zero, Nat.zero_le]
  · have hcell : x*r.b^a < r.b^(8+a) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hb)
    have hsmall : m * peak z r.b ^ (8+a) ≤ geom z r.b ^ (8+a) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_left_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt ratio) _) small
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le hd
    rw [he, lift, Nat.pow_add, Nat.add_sub_cancel_left, ← Nat.mul_assoc,
      ← Nat.succ_mul] at hy
    simp only [mass, total, lift]
    rw [he, ← Nat.add_assoc, Nat.pow_add r.b a, ← Nat.mul_assoc x]
    exact nearby hz hb hcell hsmall hy

end Classification.General.Mass.Slack

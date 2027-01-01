import Classification.General.PreInnerPhase

/-!
On the last inputs, compare the two leading quotients modulo b. The
entire count argument is a pair of integer inequalities. A good phase
increases the lower bound for the excess by one full digit modulus.
-/
namespace Classification.General.PreInner

variable {D δ d E q r L : Int}

theorem count_step (pos : 0 < D) (cost : 4*δ+12 < D)
    (lo : 0 ≤ d) (hi : d < D) (phase : E%D = d) (rem : 0 ≤ r)
    (rep : E = (D+1)*q+r-δ) (bar : -4*D ≤ E)
    (mult : D ∣ L) (le : L ≤ E) :
    L ≤ E+r+q-δ ∧ (D ≤ 2*d ∧ 4*d < 3*D → L+D ≤ E+r+q-δ) := by
  let m := E/D
  have eq : D*m+d = E := by rw [← phase]; exact Int.ediv_add_emod _ _
  have low : -4 ≤ m := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_le_mul_of_nonneg_left (by omega : m+1 ≤ -4) (by omega : 0 ≤ D)
    rw [Int.mul_add,Int.mul_one,Int.mul_comm D (-4)] at this
    omega
  have lower : L ≤ D*m := by
    apply Int.le_of_not_gt
    intro h
    have div : D ∣ L-D*m := Int.dvd_sub mult (Int.dvd_mul_right _ _)
    have := Int.le_of_dvd (by omega) div
    omega
  rw [Int.add_mul,Int.one_mul] at rep
  by_cases small : 4*d < 3*D
  · have bound : q ≤ m := by
      apply Int.le_of_not_gt
      intro h
      have := Int.mul_le_mul_of_nonneg_left (by omega : m+1 ≤ q) (by omega : 0 ≤ D)
      rw [Int.mul_add,Int.mul_one] at this
      omega
    have := Int.mul_le_mul_of_nonneg_left bound (by omega : 0 ≤ D)
    omega
  have bound : q ≤ m+1 := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_le_mul_of_nonneg_left (by omega : m+2 ≤ q) (by omega : 0 ≤ D)
    rw [Int.mul_add,Int.mul_comm D 2] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left bound (by omega : 0 ≤ D)
  rw [Int.mul_add,Int.mul_one] at this
  omega

variable {b n T t u : Nat} {A p z y : Int}

def excess (b : Nat) (A : Int) (t : Nat) (z : Int) : Int :=
  z - ↑(b*t : Nat) - (↑b-A)

theorem excess_tag (hb : 2 ≤ b) (hp : Chart.Normal b A ⟨t,z⟩ p) :
    excess b A t z % ↑(b-1 : Nat) = tag b p t := by
  have eq : Chart.phase A ⟨t,z⟩ - excess b A t z = ↑(b-1 : Nat) * ((t : Int)+1) := by
    simp only [Chart.phase,excess,Int.ofNat_mul,Int.ofNat_sub (by omega : 1 ≤ b),
      Int.mul_add,Int.mul_one,Int.sub_mul,Int.ofNat_one,Int.one_mul]
    omega
  have mod : Chart.phase A ⟨t,z⟩ % ↑(b-1 : Nat) = excess b A t z % ↑(b-1 : Nat) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [eq]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
  exact mod.symm.trans hp

theorem same_block (hb : 2 ≤ b) (hd : b ∣ T) (low : T ≤ t+b) (high : t < T)
    (low' : T ≤ u+b) (high' : u < T) :
    (digits b u : Int)-digits b t = (u : Int)-t := by
  obtain ⟨j,hj⟩ := hd
  have pos : 0 < j := by
    by_cases he : j = 0
    · rw [he,Nat.mul_zero] at hj
      omega
    omega
  have e : b*(j-1)+b=T := by rw [← Nat.mul_succ, show (j-1).succ=j by omega,hj]
  have shift (k : Nat) (hk : T ≤ k+b) (hk' : k < T) :
      digits b k = digits b (j-1) + (k-b*(j-1)) := by
    have h := digits_digit hb (j-1) (k-b*(j-1)) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at h
  rw [shift u low' high',shift t low high]
  omega

theorem last_step (hb : 128 ≤ b) (ha : 3*↑(b-1 : Nat)+16 < 4*A)
    (hd : b ∣ T) (low : T+3 < t+b) (high : t < T)
    (pos : 0 ≤ z) (small : z < ↑(b*T : Nat)) (bar : -4*↑(b-1 : Nat) ≤ excess b A t z)
    (cap : A ≤ ↑(b-1 : Nat)) (st : Projection.StableNonzero b p)
    (hp : Chart.Normal b A ⟨t,z⟩ p)
    (step : y = Chart.positive b A t z.toNat)
    (mult : (↑(b-1 : Nat) : Int) ∣ L) (le : L ≤ excess b A t z) :
    L ≤ excess b A (t+1) y ∧ (Good b (tag b p t) → L+↑(b-1 : Nat) ≤ excess b A (t+1) y) := by
  have hb' : 2 ≤ b := by omega
  let q := z.toNat/b
  let r := z.toNat%b
  have decomp : b*q+r = z.toNat := Nat.div_add_mod _ _
  have rem : r < b := Nat.mod_lt _ (by omega)
  have upper : q < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    omega
  have lower : T ≤ q+b := by
    have h : t ≤ q+4 := by
      apply Nat.le_of_not_gt
      intro far
      have := Nat.mul_le_mul_left b (by omega : q+5 ≤ t)
      rw [Nat.mul_add,Nat.mul_comm _ 5] at this
      unfold excess at bar
      omega
    omega
  have cost := same_block hb' hd (by omega : T ≤ t+b) high lower upper
  have repr : excess b A t z =
      ((↑(b-1 : Nat) : Int)+1)*((q : Int)-t)+r-((b : Int)-A) := by
    rw [excess, show (↑(b-1 : Nat) : Int)+1 = ↑b by omega,Int.mul_sub,
        ← Int.ofNat_mul, ← Int.ofNat_mul]
    omega
  obtain ⟨lo,hi⟩ := tag_bounds hb' st t
  have out := count_step (by omega) (by omega) (Int.le_of_lt lo) hi
    (excess_tag hb' hp) (Int.ofNat_nonneg r) repr bar mult le
  rw [Chart.positive,digits_eq hb' z.toNat] at step
  change y = ↑z.toNat + ↑(digits b q+r) + A - digits b t at step
  have next : excess b A (t+1) y = excess b A t z+r+((q : Int)-t)-((b : Int)-A) := by
    rw [excess,excess,Nat.mul_succ]
    omega
  rw [next]
  exact out

end Classification.General.PreInner

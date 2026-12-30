import Classification.General.FastWeight

/-!
The positive-jump estimate of FastLines §1 with z=(B−1)/B and B=b^v.
The coefficient used in the comparison is floor(B/2)+v(b−1).
All rational powers are compared by positive integer cross products.
-/

namespace Classification.General.Mass

variable {b v : Nat} {z : Weight}

/-- The loss v(b−1)/b^v is largest at b=11 and v=2. -/
theorem fast_loss (hb : 11 ≤ b) (hv : 2 ≤ v) :
    121 * (v*(b-1)) ≤ 20 * b^v := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction t with
  | zero =>
    rw [Nat.add_zero, Nat.pow_two]
    have sq := Nat.mul_le_mul_right b hb
    have rem := Nat.mul_le_mul_right (b-11) hb
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b 11] at rem
    omega
  | succ t ih =>
    have step := Nat.mul_le_mul_left (b^(2+t)) (by omega : 2 ≤ b)
    rw [Nat.mul_two] at step
    have le := Nat.le_mul_of_pos_left (b-1) (by omega : 0 < 2+t)
    rw [Nat.add_succ, Nat.succ_mul (2+t), Nat.pow_succ]
    omega

/-- Propagate a relative loss with one Bernoulli step per factor. -/
private theorem loss_power {A G T D : Nat} (loss : T*A ≤ T*G + D*A) (v : Nat) :
    T*A^v ≤ T*G^v + (v*D)*A^v := by
  by_cases cheap : A ≤ G
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cheap _))
      (Nat.le_add_right _ _)
  have le := Nat.le_of_not_ge cheap
  induction v with
  | zero => simp
  | succ v ih =>
    calc
      _ = T*A^v*A := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (T*G^v + v*D*A^v)*A := Nat.mul_le_mul_right _ ih
      _ = (T*A)*G^v + v*D*A^(v+1) := by
        rw [Nat.add_mul, Nat.pow_succ, Nat.mul_right_comm T, Nat.mul_assoc (v*D)]
      _ ≤ (T*G+D*A)*G^v + v*D*A^(v+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ loss) _
      _ ≤ (T*G*G^v+D*A*A^v) + v*D*A^(v+1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) _) _
      _ = _ := by
        rw [Nat.succ_mul v D, Nat.add_mul, Nat.pow_succ, Nat.pow_succ G v]
        ac_rfl

private theorem loss_fraction {A G B D : Nat} (pos : 0 < B)
    (loss : (2*B)*A ≤ (2*B)*G + D*A) (small : 121*D ≤ 20*B) :
    111*A ≤ 121*G := by
  have adjust := Nat.mul_le_mul_right A small
  rw [Nat.mul_assoc, Nat.mul_assoc] at adjust
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2] at loss
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm B 111, Nat.mul_left_comm B 121]
  omega

/-- In rational notation, 111 B ≤ 121 L^v. -/
theorem fast_power (hb : 11 ≤ b) (hv : 2 ≤ v) :
    let z := fastWeight b v
    111*b^v*(z.q^(b-1))^v ≤ 121*(geom z b)^v := by
  let z := fastWeight b v
  have hz : z.Valid := fast_valid hb hv
  have one : 2*z.q*(b*z.q^(b-1)) ≤ 2*z.q*geom z b + (b-1)*(b*z.q^(b-1)) := by
    calc
      _ = 2*b*z.q^(b-1)*z.q := by ac_rfl
      _ ≤ 2*geom z b*z.q + b*(b-1)*z.q^(b-1) :=
        digit_total_loss hz (fast_neighbor hb hv) b
      _ = _ := by ac_rfl
  have out := loss_fraction hz.qpos (loss_power one v) (fast_loss hb hv)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at out
  exact out

private abbrev Beats (z : Weight) (m k : Nat) :=
  m*z.n^m*z.q^k ≤ k*z.n^k*z.q^m

private theorem Beats.chain {m k l : Nat} (hz : z.Valid)
    (first : Beats z m k) (last : Beats z k l) : Beats z m l := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n := k))
  calc
    _ = m*z.n^m*z.q^k*z.q^l := by ac_rfl
    _ ≤ k*z.n^k*z.q^m*z.q^l := Nat.mul_le_mul_right _ first
    _ = k*z.n^k*z.q^l*z.q^m := by ac_rfl
    _ ≤ l*z.n^l*z.q^k*z.q^m := Nat.mul_le_mul_right _ last
    _ = _ := by ac_rfl

private theorem up_step (eq : z.q = z.n+1) {m : Nat} (le : m < z.q) :
    Beats z m (m+1) := by
  have step : m*z.q ≤ (m+1)*z.n := by
    rw [eq, Nat.mul_succ, Nat.succ_mul]
    omega
  unfold Beats
  rw [Nat.pow_succ z.q, Nat.pow_succ z.n]
  calc
    _ = (m*z.q)*(z.n^m*z.q^m) := by ac_rfl
    _ ≤ ((m+1)*z.n)*(z.n^m*z.q^m) := Nat.mul_le_mul_right _ step
    _ = _ := by ac_rfl

private theorem down_step (eq : z.q = z.n+1) {m : Nat} (ge : z.q ≤ m) :
    Beats z (m+1) m := by
  have step : (m+1)*z.n ≤ m*z.q := by
    rw [eq, Nat.mul_succ, Nat.succ_mul]
    omega
  unfold Beats
  rw [Nat.pow_succ z.q, Nat.pow_succ z.n]
  calc
    _ = ((m+1)*z.n)*(z.n^m*z.q^m) := by ac_rfl
    _ ≤ (m*z.q)*(z.n^m*z.q^m) := Nat.mul_le_mul_right _ step
    _ = _ := by ac_rfl

/-- The maximum of m z^m over natural m is attained at m=q, and
    also at q−1, for z=(q−1)/q. -/
theorem geometric_max (hz : z.Valid) (eq : z.q = z.n+1) (m : Nat) :
    m*z.n^m*z.q^z.q ≤ z.q*z.n^z.q*z.q^m := by
  have refl (k : Nat) : Beats z k k := Nat.le_refl _
  rcases Nat.le_total m z.q with le | ge
  · suffices ∀ k, m ≤ k → k ≤ z.q → Beats z m k from this _ le (Nat.le_refl _)
    intro k mk kq
    clear le
    induction k with
    | zero =>
      rw [show m = 0 by omega]
      exact refl _
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le mk with lt | same
      · exact Beats.chain hz (ih (by omega) (by omega)) (up_step eq kq)
      · rw [same]; exact refl _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge
    induction k with
    | zero => exact refl _
    | succ k ih => exact Beats.chain hz (down_step eq (Nat.le_add_right _ k)) ih

private def quadratic (n d : Nat) := 2*n*n + 2*d*n + d*(d-1)

private theorem quadratic_step (n d : Nat) :
    quadratic n (d+1) = quadratic n d + 2*n + 2*d := by
  have sq : d ≤ d*d := by
    by_cases pos : d = 0
    · simp [pos]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  rw [quadratic, quadratic, Nat.add_sub_cancel, Nat.succ_mul d d,
    Nat.mul_sub, Nat.mul_one, Nat.mul_succ 2 d, Nat.add_mul (2*d)]
  omega

/-- The first three terms of the binomial expansion, after clearing
    2 n². The induction discards only nonnegative terms. -/
private theorem quadratic_lower (n d : Nat) :
    quadratic n d*n^d ≤ 2*n*n*(n+1)^d := by
  induction d with
  | zero => simp [quadratic]
  | succ d ih =>
    have low : (2*n+2*d)*n ≤ quadratic n d := by
      rw [Nat.add_mul, quadratic]
      exact Nat.le_add_right _ _
    have step : quadratic n (d+1)*n ≤ quadratic n d*(n+1) := by
      rw [quadratic_step, Nat.add_assoc, Nat.add_mul, Nat.mul_succ]
      exact Nat.add_le_add_left low _
    calc
      _ = (quadratic n (d+1)*n)*n^d := by rw [Nat.pow_succ', Nat.mul_assoc]
      _ ≤ (quadratic n d*(n+1))*n^d := Nat.mul_le_mul_right _ step
      _ = quadratic n d*n^d*(n+1) := by ac_rfl
      _ ≤ 2*n*n*(n+1)^d*(n+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- For d ≥ (n+1)/3 and n ≥ 8 one has 8d n + 4d(d−1) ≥ 3n².
    Thus the reciprocal of z^d is at least 11/8. -/
theorem quadratic_fraction {n d : Nat} (hn : 8 ≤ n) (hd : n+1 ≤ 3*d) :
    11*n^d ≤ 8*(n+1)^d := by
  have one := Nat.mul_le_mul_right n (by omega : n ≤ 3*d)
  have two := Nat.mul_le_mul_left d (by omega : n ≤ 4*(d-1))
  rw [Nat.mul_assoc] at one
  rw [Nat.mul_left_comm] at two
  have step : 11*(n*n) ≤ 4*quadratic n d := by
    rw [quadratic, Nat.mul_assoc 2 n, Nat.mul_assoc 2 d]
    omega
  have h := Nat.le_trans (Nat.mul_le_mul_right (n^d) step) (by
    rw [Nat.mul_assoc 4]
    exact Nat.mul_le_mul_left 4 (quadratic_lower n d))
  have hp : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
  calc
    _ = 11*(n*n)*n^d := by ac_rfl
    _ ≤ 4*(2*n*n*(n+1)^d) := h
    _ = _ := by rw [show 8 = 4*2 by decide]; ac_rfl

def fastCost (b v : Nat) := b^v/2 + v*(b-1)

theorem fast_room (hb : 11 ≤ b) (hv : 2 ≤ v) :
    b^v ≤ 3*(b^v-fastCost b v) := by
  have small := fast_loss hb hv
  unfold fastCost
  omega

theorem fast_discount (hb : 11 ≤ b) (hv : 2 ≤ v) :
    let z := fastWeight b v
    11*z.n^(z.q-fastCost b v) ≤ 8*z.q^(z.q-fastCost b v) := by
  let z := fastWeight b v
  have big : 11*11 ≤ z.q := Nat.le_trans (Nat.mul_le_mul hb hb) (fast_square hb hv)
  have eq : z.q = z.n+1 := fast_neighbor hb hv
  have room : z.q ≤ 3*(z.q-fastCost b v) := fast_room hb hv
  have out := quadratic_fraction (n := z.n) (d := z.q-fastCost b v) (by omega) (by omega)
  rwa [← eq] at out

private theorem jump_width (hb : 11 ≤ b) {g k : Nat} (step : (b-1)*g ≤ b*k) :
    10*g ≤ 11*k := by
  have factor : 10*b ≤ 11*(b-1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b-1)
  calc
    _ = 10*((b-1)*g) := by ac_rfl
    _ ≤ 10*(b*k) := Nat.mul_le_mul_left _ step
    _ = 10*b*k := by rw [Nat.mul_assoc]
    _ ≤ 11*(b-1)*k := Nat.mul_le_mul_right _ factor
    _ = _ := by ac_rfl

/-- Shift the exponent by c before estimating the jump. The formula
    also applies when k < c, with the negative power cleared explicitly. -/
theorem shifted_peak {g k c : Nat} (hz : z.Valid) (neighbor : z.q = z.n+1)
    (hc : c ≤ z.q) (width : 10*g ≤ 11*k)
    (discount : 11*z.n^(z.q-c) ≤ 8*z.q^(z.q-c)) :
    10*z.q^c*g*z.n^k ≤ 8*z.q*z.n^c*z.q^k := by
  have peak := geometric_max hz neighbor k
  have qsum : z.q^c*z.q^(z.q-c) = z.q^z.q := by rw [← Nat.pow_add, Nat.add_sub_of_le hc]
  have nsum : z.n^c*z.n^(z.q-c) = z.n^z.q := by rw [← Nat.pow_add, Nat.add_sub_of_le hc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n := z.q-c))
  calc
    _ = (10*g)*(z.n^k*z.q^z.q) := by rw [← qsum]; ac_rfl
    _ ≤ (11*k)*(z.n^k*z.q^z.q) := Nat.mul_le_mul_right _ width
    _ = 11*(k*z.n^k*z.q^z.q) := by ac_rfl
    _ ≤ 11*(z.q*z.n^z.q*z.q^k) := Nat.mul_le_mul_left _ peak
    _ = (11*z.n^(z.q-c))*(z.q*z.n^c*z.q^k) := by rw [← nsum]; ac_rfl
    _ ≤ (8*z.q^(z.q-c))*(z.q*z.n^c*z.q^k) := Nat.mul_le_mul_right _ discount
    _ = _ := by ac_rfl

theorem fast_shifted (hb : 11 ≤ b) (hv : 2 ≤ v) {g k : Nat} (step : (b-1)*g ≤ b*k) :
    let z := fastWeight b v
    let c := fastCost b v
    10*z.q^c*g*z.n^k ≤ 8*z.q*z.n^c*z.q^k := by
  have hz := fast_valid hb hv
  have room : (fastWeight b v).q ≤ 3*((fastWeight b v).q-fastCost b v) := fast_room hb hv
  have pos := hz.qpos
  exact shifted_peak hz (fast_neighbor hb hv) (by omega) (jump_width hb step)
    (fast_discount hb hv)

/-- Positive-jump price for FastLines §1. In rational notation,
    g z^(k−c) ≤ (874/1000) L_z^v. This leaves 1/1000 below 7/8
    for every b ≥ 11, every v ≥ 2 and every allowed jump length. -/
theorem fast_jump (hb : 11 ≤ b) (hv : 2 ≤ v) {g k : Nat} (step : (b-1)*g ≤ b*k) :
    let z := fastWeight b v
    let c := b^v/2 + v*(b-1)
    1000*((z.q^(b-1))^v)*z.q^c*g*z.n^k ≤ 874*(geom z b)^v*z.n^c*z.q^k := by
  let z := fastWeight b v
  let c := fastCost b v
  let T := (z.q^(b-1))^v
  have price : 111*z.q*T ≤ 121*(geom z b)^v := fast_power hb hv
  have cap : 800*z.q*T ≤ 874*(geom z b)^v := by
    rw [Nat.mul_assoc] at price ⊢
    omega
  have peak : 10*z.q^c*g*z.n^k ≤ 8*z.q*z.n^c*z.q^k := fast_shifted hb hv step
  change 1000*T*z.q^c*g*z.n^k ≤ 874*(geom z b)^v*z.n^c*z.q^k
  calc
    _ = 100*T*(10*z.q^c*g*z.n^k) := by rw [show 1000 = 100*10 by decide]; ac_rfl
    _ ≤ 100*T*(8*z.q*z.n^c*z.q^k) := Nat.mul_le_mul_left _ peak
    _ = 800*z.q*T*z.n^c*z.q^k := by rw [show 800 = 100*8 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)

end Classification.General.Mass

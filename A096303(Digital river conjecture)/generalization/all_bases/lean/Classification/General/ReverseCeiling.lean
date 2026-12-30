import Classification.General.ReversePivot
import Classification.General.PrefixWindow

/-!
A reverse ceiling for b at least eleven. A constant-width digit
construction handles the short powers. For longer powers the same
bound on a much smaller input can be raised by one coefficient.
-/

namespace Classification.General.Reverse

variable {b p a c r H V : Nat}

def ceilingCost (b : Nat) := b/2+3

def Ceiling (b V a : Nat) : Prop := ∀ y ≤ V, y + digits b y ≤ V+a

theorem Ceiling.bounds (cap : Ceiling b V a) (start : H ≤ V) {d : Int}
    (cheap : d ≤ -(a : Int)) (room : V < r) : Bounded b d H r := by
  intro lo hi x order seg init
  have upper (i : Nat) (fit : i ≤ hi) (here : lo ≤ hi-i) : x (hi-i) ≤ V := by
    induction i with
    | zero => simpa using Nat.le_trans init start
    | succ i ih =>
      have last := ih (by omega) (by omega)
      rcases seg _ here (by omega) with h | ⟨y,le,step⟩
      · exact Nat.le_trans h start
      rw [show hi-(i+1)+1=hi-i by omega] at le
      have := cap _ (Nat.le_trans le last)
      omega
  have := upper (hi-lo) (by omega) (by omega)
  rw [show hi-(hi-lo)=lo by omega] at this
  omega

/-- Append any power whose preceding carry fits in the allowance. -/
theorem Ceiling.append (cap : Ceiling b V a) (hb : 2 ≤ b)
    (room : (b-1)*p ≤ V+a+2) : Ceiling b (b^p+V) (a+1) := by
  intro y hy
  by_cases high : b^p ≤ y
  · obtain ⟨t,rfl⟩ := Nat.le.dest high
    have low := cap t (by omega)
    have := digits_add_power hb p t
    omega
  have := digits_power_bound hb (by omega : y < b^p)
  omega

def seed (b : Nat) := 2*b+(b-1+2-ceilingCost b)

/-- At most one short row on each side of the pivot 2b is needed. -/
theorem seed_ceiling (hb : 11 ≤ b) : Ceiling b (seed b) (ceilingCost b-2) := by
  intro y hy
  have hb2 : 2 ≤ b := by omega
  have small : y / b ≤ 2 := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by unfold seed ceilingCost at hy; omega))
  have rem := Nat.mod_lt y (by omega : 0 < b)
  have parts := Nat.div_add_mod y b
  rw [digits_eq hb2, digits_small hb2 _ (by omega)]
  by_cases endRow : y/b=2
  · rw [endRow,Nat.mul_comm] at parts
    unfold seed ceilingCost at *
    omega
  have prev : y < 2*b := by
    have := Nat.mul_le_mul_left b (by omega : y/b ≤ 1)
    rw [Nat.mul_one] at this
    omega
  unfold seed ceilingCost
  omega

theorem power_affine (hb : 2 ≤ b) {n k : Nat} (hk : 0 < k)
    (base : a*k+c ≤ b^k) (le : k ≤ n) : a*n+c ≤ b^n := by
  obtain ⟨t,rfl⟩ := Nat.le.dest le
  induction t with
  | zero => simpa using base
  | succ t ih =>
    have := Nat.le_mul_of_pos_right a (by omega : 0 < k+t)
    have := Nat.mul_le_mul_right (b^(k+t)) hb
    rw [← Nat.add_assoc,Nat.mul_succ,Nat.pow_succ']
    omega

/-- Explicit ceilings through 31 digits using the seed itself,
one additional power, or two additional powers. -/
theorem short_ceiling (hb : 11 ≤ b) (hp : p < 32) :
    ∃ V, b^p ≤ V ∧ V < 3*b^p ∧ Ceiling b V (ceilingCost b) := by
  have hb2 : 2 ≤ b := by omega
  have base := seed_ceiling hb
  have A : 8 ≤ ceilingCost b := by unfold ceilingCost; omega
  have v : 2*b ≤ seed b ∧ seed b < 3*b := by unfold seed ceilingCost; omega
  have room : 3*b ≤ b^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have one (q) (hq : q ≤ 3) : Ceiling b (b^q+seed b) (ceilingCost b-1) := by
    rw [show ceilingCost b-1 = ceilingCost b-2+1 by omega]
    have upper := Nat.mul_le_mul_left (b-1) hq
    apply base.append hb2
    unfold seed
    omega
  by_cases zero : p=0
  · refine ⟨1,by simp [zero],by simp [zero],?_⟩
    intro y le
    rw [digits_small hb2 _ (by omega)]
    omega
  by_cases first : p=1
  · rw [first,Nat.pow_one]
    exact ⟨seed b,by omega,v.2,fun y hy => by have := base y hy; omega⟩
  have above := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 2 ≤ p)
  by_cases small : p ≤ 3
  · refine ⟨_,Nat.le_add_right _ (seed b),by omega,?_⟩
    exact fun y hy => by have := one p small y hy; omega
  have more := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ p)
  have many : (b-1)*p ≤ b^3 := by
    have ev := Nat.mul_le_mul_left (b-1) (show p ≤ 31 by omega)
    have square := Nat.pow_le_pow_left hb 2
    have cube := Nat.mul_le_mul_right b square
    rw [Nat.pow_succ]
    omega
  refine ⟨b^p+(b^3+seed b), by omega, by omega, ?_⟩
  rw [show ceilingCost b = ceilingCost b-1+1 by omega]
  exact (one _ (Nat.le_refl _)).append hb2 (by omega)

theorem room_double (hb : 11 ≤ b) (n : Nat) (hn : 2 ≤ n) :
    (b-1)*(n+n)+0 < b^n := by
  have h := power_affine (by omega : 2 ≤ b) (k:=1) (a:=2) (c:=2) (by decide)
    (by simpa using (show 4 ≤ b by omega)) (show 1 ≤ n-1 by omega)
  have e : (b-1)*(n+n) < b*b^(n-1) :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (by omega : b-1 < b) (by omega : 0 < n+n))
      (Nat.mul_le_mul_left _ (by omega))
  rwa [← Nat.pow_succ',show (n-1).succ=n by omega] at e

theorem split_height (hb : 11 ≤ b) (large : 32 ≤ p) :
    ∃ r < p, (b-1)*p ≤ b^r ∧ (r+1+(r+1)+2)+(r+1+(r+1)+2) ≤ p := by
  let r := p/8
  have hr : 4 ≤ r := by unfold r; omega
  have h := power_affine (by omega : 2 ≤ b) (k:=3) (a:=8) (c:=16) (by decide)
    (Nat.le_trans (by decide : 8*3+16 ≤ 11^3) (Nat.pow_le_pow_left hb _))
    (show 3 ≤ r-1 by omega)
  refine ⟨r,by unfold r; omega,?_,by unfold r; omega⟩
  calc
    _ ≤ b*b^(r-1) := Nat.mul_le_mul (by omega) (by unfold r at *; omega)
    _ = _ := by rw [← Nat.pow_succ',show (r-1).succ=r by omega]

/-- A uniform ceiling at every power from a fixed half-base cost. -/
theorem half_power (hb : 11 ≤ b) (p : Nat) :
    Bounded b (-(ceilingCost b : Int)) (b^p) (3*b^p) := by
  have hb2 : 2 ≤ b := by omega
  have cost : 0 < ceilingCost b := by unfold ceilingCost; omega
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro lo' hi' x' early seg start
    by_cases small : p < 32
    · obtain ⟨V,lo,hi,bound⟩ := short_ceiling hb small
      exact bound.bounds lo (Int.le_refl _) hi early seg start
    obtain ⟨r,low,init,fit⟩ := split_height hb (by omega : 32 ≤ p)
    let d : Int := -(ceilingCost b : Int)
    have next : 3*b^r ≤ b^(r+1) := by
      rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    have small' : (b-1)*p < b^(r+1) :=
      Nat.lt_of_le_of_lt init (Nat.pow_lt_pow_of_lt hb2 (Nat.lt_succ_self _))
    have prior : Bounded b (d+1-1) ((b-1)*p) (b^(r+1)) :=
      Bounded.weaken (ih r low) (by unfold d; omega) init next
    have raised : Bounded b (d+1) ((b-1)*p) (b^p) :=
      Bounded.weaken (raise_coefficient hb2 (by unfold d; omega : d+1 ≤ (↑(0:Nat) : Int))
        (by decide : 0 < 2) (room_double hb) small' prior)
          (Int.le_refl _) (Nat.le_refl _) (Nat.pow_le_pow_right (by omega) fit)
    have lift : Bounded b d (b^p) (b^p+b^p) :=
      raised.pivot hb2 (Nat.le_add_right _ _) (by unfold d; omega)
    exact lift.weaken (Int.le_refl _) (Nat.le_refl _) (by omega) early seg start

theorem half_ceiling (hb : 11 ≤ b) (hh : 1 ≤ H) :
    Bounded b (-(ceilingCost b : Int)) H (3*b*H) := by
  obtain ⟨p,_,lower,higher⟩ := scaled_power_window (by omega : 2 ≤ b) Nat.zero_lt_one
    (by simpa using hh : 1*b^0 ≤ H)
  rw [Nat.one_mul] at lower higher
  have space : 3*b^(p+1) ≤ 3*b*H := by
    rw [Nat.pow_succ', ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ lower
  intro lo hi x le seg init
  exact Bounded.weaken (half_power hb _) (Int.le_refl _) (Nat.le_of_lt higher) space le seg init

/-- Both the last row and the preceding row can contribute a maximum. -/
theorem row_ceiling (hb : 2 ≤ b) (hk : p ≤ b) (pay : 2*p ≤ b+c+3) :
    Ceiling b ((b-1)*p) (b-1+c) := by
  intro y hy
  have hy' : y < b^2 := by
    rw [Nat.pow_two]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hy (Nat.mul_le_mul_left _ hk))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have dm := Nat.div_add_mod y b
  have low := Nat.mod_lt y (by omega : 0 < b)
  have quo : y/b < b := by
    rw [Nat.pow_two] at hy'
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hy'
  rw [digits_eq hb,digits_small hb _ quo]
  have bound : (b-1)*p + p = b*p := by rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  by_cases empty : p = 0
  · subst p
    rw [Nat.mul_zero] at hy ⊢
    simp [show y = 0 by omega]
  have hrow : y/b < p := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.mul_comm p]
    omega
  by_cases h : y/b+1 = p
  · have hz : b*p = b*(y/b)+b := by rw [← h, Nat.mul_succ]
    omega
  have old := Nat.mul_le_mul_left b (by omega : y/b+2 ≤ p)
  rw [Nat.mul_add, Nat.mul_two] at old
  omega

end Classification.General.Reverse

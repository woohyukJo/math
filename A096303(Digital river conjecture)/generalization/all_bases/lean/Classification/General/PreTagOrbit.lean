import Classification.General.GroupData

/-! Powers b^k eventually generate exactly the same additive
subgroup of the phase indices. Eight steps suffice because the
period on every checked row is less than 256. -/
namespace Classification.General.PreTag

variable {b e k s i j : Nat} {r : Obstruction.Row}

private theorem nextSize (e b k : Nat) :
    Nat.gcd e (b^(k+1)) = Nat.gcd e (b*Nat.gcd e (b^k)) := by
  rw [← Nat.gcd_mul_left,← Nat.gcd_assoc,Nat.gcd_mul_left_right,Nat.pow_succ']

private theorem stays (e b i : Nat)
    (eq : Nat.gcd e (b^(i+1)) = Nat.gcd e (b^i)) (le : i ≤ k) :
    Nat.gcd e (b^k) = Nat.gcd e (b^i) := by
  obtain ⟨n,rfl⟩ := Nat.le.dest le
  clear le
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,nextSize,ih,← nextSize,eq]

private theorem settles (pos : 0 < e) (size : e < 256) (large : 8 ≤ k) :
    Nat.gcd e (b^k) = Nat.gcd e (b^8) := by
  by_cases good : ∃ i < 8, Nat.gcd e (b^(i+1)) = Nat.gcd e (b^i)
  · obtain ⟨j,low,eq⟩ := good
    exact (stays _ _ _ eq (by omega)).trans (stays _ _ _ eq (by omega : j ≤ 8)).symm
  have growth (i : Nat) (small : i ≤ 8) : 2^i ≤ Nat.gcd e (b^i) := by
    induction i with
    | zero => exact Nat.gcd_pos_of_pos_left _ pos
    | succ i ih =>
      have prev := ih (by omega)
      have gt := Nat.gcd_pos_of_pos_left (b^i) pos
      have more := Nat.gcd_dvd_gcd_of_dvd_right e
        (Nat.pow_dvd_pow b (show i ≤ i+1 by omega))
      obtain ⟨m,eq⟩ := more
      have high : 2 ≤ m := by
        by_cases zero : m=0
        · rw [zero,Nat.mul_zero] at eq
          have := Nat.gcd_pos_of_pos_left (b^(i+1)) pos
          omega
        by_cases one : m=1
        · rw [one,Nat.mul_one] at eq
          exact False.elim (good ⟨i,by omega,eq⟩)
        omega
      change 2^(i+1) ≤ Nat.gcd e (b^(i+1))
      rw [Nat.pow_succ,eq]
      exact Nat.mul_le_mul prev high
  have high := growth 8 (Nat.le_refl _)
  have low := Nat.gcd_le_left (b^8) pos
  omega

theorem gcd_eq (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k) :
    Nat.gcd r.ell (r.b^k) = r.groups := by
  have h := Obstruction.row_metadata hr
  simp only [Obstruction.Row.metadata,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨bounds,_⟩,_⟩,eq⟩,_⟩,_⟩ := h
  rw [settles (by omega) (by omega) hk]
  exact eq

private def Reach (e s z : Nat) := ∃ n, n*s%e = z%e

private theorem Reach.add (a : Reach e s i) (b : Reach e s j) : Reach e s (i+j) := by
  obtain ⟨u,ua⟩ := a
  obtain ⟨v,vb⟩ := b
  exact ⟨u+v,by rw [Nat.add_mul,Nat.add_mod,ua,vb,← Nat.add_mod]⟩

private theorem Reach.mul (a : Reach e s i) (v : Nat) : Reach e s (v*i) := by
  obtain ⟨u,ua⟩ := a
  exact ⟨v*u,by rw [Nat.mul_assoc,← Nat.mul_mod_mod,ua,Nat.mul_mod_mod]⟩

private theorem Reach.sub (a : Reach e s i) (b : Reach e s j) (pos : 0 < e) (le : j ≤ i) :
    Reach e s (i-j) := by
  obtain ⟨u,eq⟩ := a.add (b.mul (e-1))
  have arr : i+(e-1)*j=(i-j)+e*j := by
    have := Nat.succ_mul (e-1) j
    rw [show (e-1).succ=e by omega] at this
    omega
  exact ⟨u,by rw [eq,arr,Nat.add_mul_mod_self_left]⟩

private theorem Reach.gcd (a : Reach e s i) (b : Reach e s j) (pos : 0 < e) :
    Reach e s (Nat.gcd i j) := by
  induction i,j using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    have eq := Nat.mod_add_div n m
    rw [Nat.mul_comm m] at eq
    apply ih _ a
    rw [show n%m=n-n/m*m by omega]
    exact b.sub (a.mul _) pos (by omega)

/-- Any two indices in one group are connected by forward jumps
of exactly b^k clocks. There is no divisibility restriction on b-1. -/
theorem reach (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k)
    (same : i%r.groups=j%r.groups) :
    ∃ n, (n*r.b^k+i)%r.ell = j%r.ell := by
  have pos := (Obstruction.row_period hr).pos
  have zero : Reach r.ell (r.b^k) r.ell :=
    ⟨0,by rw [Nat.zero_mul,Nat.zero_mod,Nat.mod_self]⟩
  have one : Reach r.ell (r.b^k) (r.b^k) := ⟨1,by rw [Nat.one_mul]⟩
  have base := zero.gcd one pos
  rw [gcd_eq hr hk] at base
  let z := j+r.ell*i
  have top : i ≤ z := Nat.le_trans (Nat.le_mul_of_pos_left i pos) (Nat.le_add_left _ _)
  have eq : z%r.groups=i%r.groups := by
    rw [show z=j+r.ell*i by rfl,← Nat.add_mod_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Obstruction.row_groups hr).2.1 i),
      Nat.add_zero,same]
  have dv : r.groups ∣ z-i := by
    have dif := Nat.mod_add_div z r.groups
    have low := Nat.mod_add_div i r.groups
    rw [eq] at dif
    exact ⟨z/r.groups-i/r.groups,by rw [Nat.mul_sub]; omega⟩
  obtain ⟨t,ht⟩ := dv
  rw [Nat.mul_comm] at ht
  obtain ⟨n,hit⟩ := base.mul t
  refine ⟨n,?_⟩
  rw [← Nat.mod_add_mod,hit,← ht,Nat.mod_add_mod,Nat.sub_add_cancel top]
  exact Nat.add_mul_mod_self_left _ _ _

end Classification.General.PreTag

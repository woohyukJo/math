import Classification.General.Reverse

/-! A power-of-b pivot in the reverse comparison bounds an affine floor
below b^h. A second, rounded pivot gives the relative estimate (5)
of AnyStride §1 at stride one. -/
namespace Classification.General.Reverse

variable {b H F lo hi B r : Nat} {a : Int} {x : Nat → Nat}

private theorem digit_succ (hb : 2 ≤ b) (x : Nat) :
    digits b (x+1) ≤ digits b x + 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have split := Nat.div_add_mod x b
    have room := Nat.mod_lt x (by omega : 0 < b)
    by_cases h : x%b + 1 < b
    · rw [show x+1 = b*(x/b)+(x%b+1) by omega, digits_digit hb _ _ h, digits_eq hb x]
      omega
    have smaller := ih (x/b) (Nat.div_lt_self (by omega) hb)
    rw [show x+1 = b*(x/b+1)+0 by rw [Nat.mul_succ]; omega, digits_digit hb _ _ (by omega),
        digits_eq hb x]
    omega

/-- Adding a single nonzero digit increases the digit sum by at most one. -/
theorem digits_add_power (hb : 2 ≤ b) (r x : Nat) :
    digits b (b^r+x) ≤ 1 + digits b x := by
  have split := Nat.div_add_mod x (b^r)
  rw [Nat.mul_comm (b^r) (x/b^r)] at split
  have room := Nat.mod_lt x (Nat.pow_pos (n := r) (by omega : 0 < b))
  have old := digits_prefix hb (x/b^r) r _ room
  have next := digits_prefix hb (x/b^r+1) r _ room
  rw [split] at old
  rw [Nat.succ_mul, show x/b^r*b^r+b^r+x%b^r = b^r+x by omega] at next
  have := digit_succ hb (x/b^r)
  omega

private theorem digits_add_multiple (hb : 2 ≤ b) (r q x : Nat) :
    digits b (q*b^r+x) ≤ q + digits b x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := digits_add_power hb r (q*b^r+x)
    rw [Nat.succ_mul, Nat.add_comm (q*b^r), Nat.add_assoc]
    omega

/-- A crossing from below P is absorbed by the new floor. Above P the
coefficient increases by at most the digit cost of adding P. -/
theorem Segment.shift (seg : Segment b a H lo hi x) {P q : Nat}
    (hH : H ≤ P + F) (cross : ∀ y < P, (digits b y : Int)+a ≤ ↑F)
    (add : ∀ y, digits b (P+y) ≤ q + digits b y) :
    Segment b (a+q) F lo hi (fun t => x t - P) := by
  intro t ht ht'
  dsimp only
  rcases seg t ht ht' with h | ⟨y, hy, hs⟩
  · exact .inl (by omega)
  by_cases hsmall : y < P
  · have := cross y hsmall
    exact .inl (by omega)
  by_cases hlow : x t ≤ P
  · exact .inl (by omega)
  have hd := add (y-P)
  rw [Nat.add_sub_of_le (by omega : P ≤ y)] at hd
  exact .inr ⟨y-P, by omega, by omega⟩

/-- Excess over b^r follows a reverse comparison with coefficient a+1. -/
theorem Segment.pivot (seg : Segment b a H lo hi x) (hb : 2 ≤ b)
    (hH : H ≤ b^r + F) (hF : (↑((b-1)*r) : Int) + a ≤ ↑F) :
    Segment b (a+1) F lo hi (fun t => x t - b^r) := by
  apply seg.shift hH _ (digits_add_power hb r)
  intro y hy
  have := digits_power_bound hb hy
  omega

theorem Bounded.pivot (h : Bounded b (a+1) F B) (hb : 2 ≤ b)
    (hH : H ≤ b^r + F) (hF : (↑((b-1)*r) : Int) + a ≤ ↑F) :
    Bounded b a H (b^r+B) := by
  intro lo hi x hle seg init
  have := h hle (seg.pivot hb hH hF) (by omega)
  omega

private theorem power_interval {G N h : Nat} (hg : 2 ≤ G) (hh : G^N ≤ h) :
    ∃ ℓ : Nat, N ≤ ℓ ∧ G^ℓ ≤ h ∧ h < G^(ℓ+1) := by
  suffices ∀ k : Nat, h < G^k → ∃ ℓ : Nat, N ≤ ℓ ∧ G^ℓ ≤ h ∧ h < G^(ℓ+1) from
    this h (pow_grows hg h)
  intro k
  induction k with
  | zero =>
    have := Nat.pow_pos (n := N) (by omega : 0 < G)
    rw [Nat.pow_zero]
    omega
  | succ k ih =>
    intro hk
    by_cases h : h < G^k
    · exact ih h
    refine ⟨k, ?_, by omega, hk⟩
    by_cases hn : N ≤ k
    · exact hn
    have := Nat.pow_le_pow_right (by omega : 0 < G) (by omega : k+1 ≤ N)
    omega

private theorem sum_powers (hb : 2 ≤ b) {r s h : Nat} (hr : r < h) (hs : s < h) :
    b^r + b^s ≤ b^h := by
  have hbp : 0 < b := by omega
  have := Nat.pow_le_pow_right hbp (by omega : r ≤ h-1)
  have := Nat.pow_le_pow_right hbp (by omega : s ≤ h-1)
  have h2 := Nat.mul_le_mul_left (b^(h-1)) hb
  rw [← Nat.pow_succ, show (h-1).succ = h by omega] at h2
  omega

private theorem cover_floor {G k ℓ u c h : Nat} (hg : 2 ≤ G) (hh : h < G^(ℓ+1))
    (hG : G ≤ b^k) (hu : u*G+c ≤ b^k) :
    u*h+c ≤ b^(k*(ℓ+1)) := by
  have hp := Nat.pow_pos (n := ℓ) (by omega : 0 < G)
  have absorb := Nat.le_mul_of_pos_right c hp
  rw [Nat.pow_succ, Nat.mul_comm] at hh
  have hlow := Nat.mul_le_mul_left u (Nat.le_of_lt hh)
  have cap := Nat.mul_le_mul hu (Nat.pow_le_pow_left hG ℓ)
  rw [Nat.add_mul, Nat.mul_assoc] at cap
  rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm ((b^k)^ℓ)]
  omega

private theorem exponent_room {A C ℓ : Nat}
    (large : 6^A*ℓ+6^A*C < 2^ℓ) :
    (ℓ+C)*6^(A+(b-1)*ℓ) < (2*6^(b-1))^ℓ := by
  rw [← Nat.mul_add, Nat.mul_comm] at large
  rw [Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_pow]
  exact Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- Every fixed affine floor stays strictly below the physical block
width for all sufficiently large heights. The two exponents are fitted
between successive powers of G = 2·6^(b-1). -/
theorem affine_bound (hb : 2 ≤ b) (a : Int) (u c : Nat) :
    ∃ N : Nat, ∀ h ≥ N, Bounded b a (u*h+c) (b^h) := by
  let A := a.toNat+1
  obtain ⟨C, _, crude⟩ := crude_bound hb A
  let G := 2*6^(b-1)
  have hbg : b ≤ G := by
    have := pow_grows (by decide : 2 ≤ 6) (b-1)
    unfold G
    omega
  have hg : 2 ≤ G := Nat.le_trans hb hbg
  let k := G+u*G+c
  have hk := pow_grows hb k
  have hG : G ≤ b^k := Nat.le_trans (by unfold k; omega : G ≤ k) (Nat.le_of_lt hk)
  have hu : u*G+c ≤ b^k := Nat.le_trans (by unfold k; omega : u*G+c ≤ k) (Nat.le_of_lt hk)
  obtain ⟨n, hn⟩ := affine_pow hb ((b-1)*k) ((b-1)*k+A)
  obtain ⟨m, hm⟩ := affine_pow (by decide : 2 ≤ 2) (6^A) (6^A*C)
  refine ⟨G^(n+m), ?_⟩
  intro h hh
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := power_interval hg hh
  let r := k*(ℓ+1)
  let F := (b-1)*r+A
  let s := (ℓ+C)*6^(A+(b-1)*ℓ)
  have hsmall : F < b^ℓ := by
    unfold F r
    rw [Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    exact hn _ (by omega)
  have hr : r < h := by
    have le : r ≤ F := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < b-1))
      (Nat.le_add_right _ A)
    exact Nat.lt_of_le_of_lt le
      (Nat.lt_of_lt_of_le hsmall (Nat.le_trans (Nat.pow_le_pow_left hbg ℓ) hlo))
  have hs : s < h := Nat.lt_of_lt_of_le (exponent_room (hm ℓ (by omega))) hlo
  have hfloor : u*h+c ≤ b^r + F :=
    Nat.le_trans (cover_floor hg hhi hG hu) (Nat.le_add_right _ _)
  have crossing : (↑((b-1)*r) : Int)+a ≤ ↑F := by unfold F A; omega
  have residual : Bounded b (a+1) F (b^s) :=
    Bounded.weaken (crude ℓ F hsmall) (by unfold A; omega) (Nat.le_refl _) (Nat.le_refl _)
  intro lo hi x hle seg init
  exact Nat.lt_of_lt_of_le (Bounded.pivot residual hb hfloor crossing hle seg init)
    (sum_powers hb hr hs)

/-- Given a positive denominator, the excess over every sufficiently
large floor is smaller than this prescribed fraction of the floor.
This is the quantifier form of the preliminary asymptotic (5). -/
theorem relative_bound (hb : 2 ≤ b) (a : Int) {k : Nat} (hk : 0 < k) :
    ∃ T : Nat, ∀ H ≥ T, Bounded b a H (H+H/k) := by
  let R := k+k
  let Q := b^(R+1)
  let c := (b-1)*(R+1)+a.toNat
  obtain ⟨n, lim⟩ := affine_bound hb (a+Q) (b-1) c
  refine ⟨b^(n+R), ?_⟩
  intro H hH
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := power_interval hb hH
  let r := ℓ-R
  have hr : n ≤ r := by unfold r; omega
  have split : r+R = ℓ := by unfold r; omega
  have size : b^r*Q = b^(ℓ+1) := by
    unfold Q
    rw [← Nat.pow_add, ← Nat.add_assoc, split]
  have slack : b^r+b^r ≤ H/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.add_mul, ← Nat.mul_add]
    have stretch := Nat.mul_le_mul_left (b^r) (Nat.le_of_lt (pow_grows hb R))
    rw [← Nat.pow_add, split] at stretch
    exact Nat.le_trans stretch hlo
  let q := H/b^r+1
  let P := q*b^r
  let F := (b-1)*r+c
  have hp : 0 < b^r := Nat.pow_pos (by omega)
  have hq : q ≤ Q := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm, size]
    exact hhi
  have cover : H < P := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have near : P ≤ H+b^r := by
    have := Nat.div_mul_le_self H (b^r)
    unfold P q
    rw [Nat.succ_mul]
    omega
  have high : P ≤ b^(ℓ+1) := by
    rw [← size, Nat.mul_comm (b^r)]
    exact Nat.mul_le_mul_right _ hq
  have crossing (y : Nat) (hy : y < P) : (digits b y : Int)+a ≤ ↑F := by
    have hd := digits_power_bound hb (Nat.lt_of_lt_of_le hy high)
    rw [← split, Nat.add_assoc, Nat.mul_add] at hd
    unfold F c
    omega
  intro lo hi x hle seg init
  have residual := seg.shift (by omega : H ≤ P+F) crossing (digits_add_multiple hb r q)
  have bound := lim r hr hle (residual.weaken (by omega : a+q ≤ a+Q) (Nat.le_refl F))
    (by omega)
  omega

/-- The additive constant in an affine floor can be absorbed into any
fixed positive fraction of the height. -/
theorem affine_tight (hb : 2 ≤ b) (a : Int) {u k : Nat} (hu : 0 < u)
    (c : Nat) (hk : 0 < k) :
    ∃ N : Nat, ∀ h ≥ N, Bounded b a (u*h+c) (u*h+h/k) := by
  let q := k+k
  let R := (u+1)*q
  have hq : 0 < q := by unfold q; omega
  obtain ⟨T, bound⟩ := relative_bound hb a (Nat.mul_pos (Nat.succ_pos u) hq)
  refine ⟨T+c*q+c, ?_⟩
  intro h hh
  let F := u*h+c
  have large : T ≤ F := by
    have := Nat.le_mul_of_pos_left h hu
    unfold F
    omega
  have hc : c ≤ h/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hr : F/R ≤ h/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos u)
    have hd := Nat.div_mul_le_self F R
    rw [← Nat.mul_assoc, Nat.mul_comm (u+1) (F/R), Nat.mul_assoc]
    exact Nat.le_trans hd (by unfold F; rw [Nat.succ_mul]; omega)
  have two : h/q+h/q ≤ h/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.add_mul, ← Nat.mul_add]
    exact Nat.div_mul_le_self h q
  have cap : F+F/R ≤ u*h+h/k := by unfold F at *; omega
  intro lo hi x hle seg init
  exact Nat.lt_of_lt_of_le (bound F large hle seg init) cap

end Classification.General.Reverse

import Classification.General.FreeTrace
import Classification.General.Peel
import Classification.General.Realization

/-! Joining the three decreasing intervals in FiniteBridge §3.
The final phase follows from divisibility of the translations alone,
so any available layout can certify it before the increasing rows are built. -/
namespace Classification.General

variable {b m M Q n K j W C v R d0 a0 c : Nat} {A : Int}

private theorem cast_leadCost (hc : (c : Int) = d0+A) (b τ t : Nat) :
    (leadCost b c τ t : Int) =
      if t+2 ≤ τ then (d0 : Int)+A+↑(digits b (τ-2-t)) else 0 := by
  unfold leadCost
  split <;> omega

/-- The zero translations before row `j`, the free rows down to `Q+1`,
and the final removal rows have one common interpolation table. -/
theorem join_decreasing (hb : 3 ≤ b) (hn : n = b*Q-1) (hj : j ≤ n)
    {τ w k a x out z y : Fin M → Nat} {P : Nat → Int} {p : Nat → Fin M → Int}
    (ha0 : (a0 : Int) = R+A) (hc : (c : Int) = d0+A)
    (hτ : ∀ i, 1 ≤ τ i ∧ τ i ≤ n-j)
    (hx : ∀ i, x i = leadRun b c (τ i) (leadStart b a0 (τ i) (w i)) (n-j))
    (ha : ∀ i, k i + a i = K) (hy : ∀ i, z i + y i + 1 = C)
    (free : FreeTrace b j (Q+1) x (fun i => k i*W+(n-(Q+1))*v+out i))
    (peel : PeelTrace b Q n K C v W k out z P p) :
    ∃ (T : Nat → Int) (r : Fin M → Nat → Int),
      (∀ u, 0 < u → u ≤ n → ((b-1 : Nat) : Int) ∣ T u) ∧
      (∀ u, 0 < u → b*u ≤ n → T (b*u) = T u) ∧
      (∀ i, DecreasingCertificate b d0 R (τ i) (w i) n (a i) W (y i) A (r i) T) := by
  obtain ⟨hl, F, f, fs, ff, rows⟩ := free
  let T := fun u => if u ≤ Q+1 then P u else if u ≤ j then F u else 0
  let r := fun i u => if u ≤ Q+1 then p u i else if u ≤ j then (f u i : Int)
    else ↑(leadRun b c (τ i) (leadStart b a0 (τ i) (w i)) (n-u))
  have low (i : Fin M) (u : Nat) (hu : u ≤ Q+1) : r i u = p u i := if_pos hu
  have middle (i : Fin M) (u : Nat) (hu : Q+1 ≤ u) (hu' : u ≤ j) : r i u = ↑(f u i) := by
    by_cases h : u ≤ Q+1
    · rw [low i _ h, show u = Q+1 by omega, ff, peel.start]
    simp [r, h, hu']
  have high (i : Fin M) (u : Nat) (hu : j ≤ u) :
      r i u = ↑(leadRun b c (τ i) (leadStart b a0 (τ i) (w i)) (n-u)) := by
    by_cases h : u ≤ j
    · rw [show u = j by omega, middle i _ hl (Nat.le_refl _), fs, hx]
    simp [r, h, show ¬ u ≤ Q+1 by omega]
  refine ⟨T, r, ?_, ?_, ?_⟩
  · intro u hu _
    unfold T
    split
    · exact (peel.rows u hu (by omega)).1
    split
    · exact (rows u (by omega) (by omega)).1
    exact Int.dvd_zero _
  · intro u hu hbu
    have huQ : u ≤ Q := Nat.le_of_mul_le_mul_left (c := b) (by omega) (by omega)
    rw [show T u = P u from if_pos (by omega)]
    by_cases h : b*u ≤ Q+1
    · rw [show T (b*u) = P (b*u) from if_pos h, peel.same u hu h]
    rw [peel.zero u hu (by omega) (by omega) (by omega)]
    unfold T
    rw [if_neg h]
    split
    · exact (rows _ (by omega) (by omega)).2.1 (Nat.dvd_mul_right b u)
    rfl
  · intro i
    obtain ⟨hi, hi'⟩ := hτ i
    have row (u : Nat) (hu : 1 ≤ u) (hu' : u ≤ n) :
        0 ≤ r i u ∧ r i (u-1) = (step b 0 (r i u).toNat : Int) + T u +
          (if n-u+2 ≤ τ i then (d0 : Int)+A+↑(digits b (τ i-2-(n-u))) else 0) := by
      by_cases h : u ≤ j
      · rw [if_neg (by omega : ¬ n-u+2 ≤ τ i), Int.add_zero]
        by_cases e : u ≤ Q+1
        · rw [low i u e, low i (u-1) (by omega), show T u = P u from if_pos e]
          exact (peel.rows u hu e).2 i
        rw [middle i u (by omega) h, middle i (u-1) (by omega) (by omega),
            Int.toNat_ofNat, show T u = F u by simp [T, e, h]]
        exact ⟨Int.ofNat_nonneg _, (rows u (by omega) h).2.2 i⟩
      rw [high i u (by omega), high i (u-1) (by omega), Int.toNat_ofNat,
          show n-(u-1) = n-u+1 by omega, leadRun, Int.ofNat_add, cast_leadCost hc,
          show T u = 0 by simp [T, h, show ¬ u ≤ Q+1 by omega], Int.add_zero]
      exact ⟨Int.ofNat_nonneg _, rfl⟩
    refine ⟨hi, by omega, ?_, ?_, fun u h h' => (row u h h').1, fun u h h' => (row u h h').2⟩
    · rw [high i n hj, Nat.sub_self, leadRun, leadStart, Int.ofNat_add, Int.ofNat_add, ha0]
    · rw [low i 0 (Nat.zero_le _), peel.finish, ← ha i, Nat.add_mul]
      have := hy i
      omega

variable {τ w a y ζ : Nat} {r T : Nat → Int}

/-- The signed translations are multiples of `m`. Thus every row, even
the possibly negative output at zero, agrees modulo `m` with the run
obtained by keeping the initial lead costs and omitting all translations. -/
theorem DecreasingCertificate.lead_mod
    (cert : DecreasingCertificate b d0 R τ w n a W y A r T)
    (hb : 2 ≤ b) (hD : m ∣ b-1) (ha0 : (a0 : Int) = R+A) (hc : (c : Int) = d0+A)
    (mult : ∀ u, 0 < u → u ≤ n → ((b-1 : Nat) : Int) ∣ T u)
    (t : Nat) (ht : t ≤ n) :
    r (n-t) % (m : Int) =
      (leadRun b c τ (leadStart b a0 τ w) t : Int) % (m : Int) := by
  induction t with
  | zero =>
    rw [Nat.sub_zero, cert.start, leadRun, leadStart, Int.ofNat_add, Int.ofNat_add, ha0]
  | succ t ih =>
    let x := leadRun b c τ (leadStart b a0 τ w) t
    have hp : 1 ≤ n-t := by omega
    have hn : n-t ≤ n := by omega
    have hm : (r (n-t)).toNat % m = x % m := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_emod, Int.ofNat_emod, Int.toNat_of_nonneg (cert.nonneg _ hp hn)]
      exact ih (by omega)
    have hs : step b 0 (r (n-t)).toNat % m = step b 0 x % m := by
      rw [lead_step_mod hb hD, lead_step_mod hb hD, ← Nat.mul_mod_mod, hm, Nat.mul_mod_mod]
    have hT : T (n-t) % (m : Int) = 0 :=
      Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.ofNat_dvd.mpr hD) (mult _ hp hn))
    have he : ((step b 0 (r (n-t)).toNat : Int)+T (n-t)) % ↑m = (step b 0 x : Int) % ↑m := by
      rw [← Int.add_emod_emod, hT, Int.add_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, hs]
    rw [← Nat.sub_sub, cert.update _ hp hn, show n-(n-t) = t by omega, leadRun,
        Int.ofNat_add, cast_leadCost hc, ← Int.emod_add_emod, he, Int.emod_add_emod]

/-- Extract the required increasing phase from any decreasing certificate.
In particular no choice of increasing multiplier or aligned baseline is
needed to determine this phase. -/
theorem DecreasingCertificate.phase
    (cert : DecreasingCertificate b d0 R τ w n a W y A r T)
    (hb : 2 ≤ b) (hD : m ∣ b-1) (hW : b-1 ∣ W)
    (ha0 : (a0 : Int) = R+A) (hc : (c : Int) = d0+A)
    (hr : ((R : Int) % ↑(b-1) + (d0 : Int) % ↑(b-1)) % ↑(b-1) = (1 : Int) % ↑(b-1))
    (hd : ((d0 : Int)+A) % ↑(b-1) = (2 : Int) % ↑(b-1))
    (hζ : ((ζ : Int)+τ+w+A) % ↑m = (1 : Int) % ↑m)
    (mult : ∀ u, 0 < u → u ≤ n → ((b-1 : Nat) : Int) ∣ T u) :
    (y+1) % m = 2^(n+1)*ζ % m := by
  have hr0 := cert.lead_mod hb hD ha0 hc mult n (Nat.le_refl _)
  rw [Nat.sub_self] at hr0
  have lead := lead_phase_int hb hD cert.lead ha0 hc hr hd hζ cert.length
  have hz : (r 0 + ↑(2^(n+1)*ζ : Nat)) % (m : Int) = 0 := by
    rw [← Int.emod_add_emod, hr0, Int.emod_add_emod, ← Int.ofNat_add,
        ← Int.ofNat_emod, lead, Int.ofNat_zero]
  have hmul := Int.ofNat_dvd.mpr (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hD hW) a)
  have hsum := Int.dvd_add hmul (Int.dvd_of_emod_eq_zero hz)
  rw [cert.finish] at hsum
  apply Eq.symm
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod, Int.ofNat_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  rw [show (↑(2^(n+1)*ζ : Nat) : Int) - ↑(y+1) =
        ↑(a*W) + (-↑(a*W) - 1 - ↑y + ↑(2^(n+1)*ζ : Nat)) by omega]
  exact hsum

/-- A preliminary layout with constant prescribed digit sums always
exists. It can be used to obtain the output phase before choosing the
layout that will realize the increasing rows. -/
theorem phase_layout (hb : 2 ≤ b) (n K : Nat) {L e : Nat} (hL : L < b^e) :
    ∃ v W : Nat, Layout b n K L ((b-1)*b^e) v W := by
  obtain ⟨p0, ready⟩ := layout_ready (n := n) (K := K) hb hL
  obtain ⟨v0, choose⟩ := interpolate hb ((n+1)*K) (fun _ => 0)
    (fun _ _ _ => Int.dvd_zero _) (fun _ _ _ => rfl)
  let p := p0+v0
  have hv : v0 ≤ (b-1)*b^p := by
    have := pow_grows hb p
    have := Nat.le_mul_of_pos_left (b^p) (by omega : 0 < b-1)
    unfold p at *
    omega
  obtain ⟨Z, hp, hd, hs⟩ := choose _ hv (Nat.dvd_mul_right _ _)
  obtain ⟨l, pad⟩ := ready p (by unfold p; omega)
  refine ⟨_, _, pad l (Nat.le_refl _) Z hp hd ?_⟩
  intro i t hi hi' ht _
  apply Int.ofNat_inj.mp
  have le := Nat.mul_le_mul_right K (Nat.succ_le_succ ht)
  rw [hs i hi (Nat.le_trans hi' le), Int.add_zero]

end Classification.General

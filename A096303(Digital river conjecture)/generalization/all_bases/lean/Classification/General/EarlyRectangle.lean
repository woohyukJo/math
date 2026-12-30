import Classification.General.BridgeCycle

/-!
A bounded rectangle suffices at the last block. Its usable entries can
be selected before placement. On every admissible placement, a physical
hit automatically passes the cycle filter.
-/
namespace Classification.General

variable {b m α e d0 h Y x y T W u η τ w : Nat} {A : Int}

theorem radix_pow_mod (hb : 2 ≤ b) (hd : m ∣ b-1) (n : Nat) :
    b^n % m = 1 % m := by
  have step : b % m = 1 % m := by
    conv => lhs; rw [show b = b-1+1 by omega]
    rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, step, ih, ← Nat.mul_mod, Nat.one_mul]

private theorem cast_dvd {u v : Nat} (e : u%m = v%m) :
    (m : Int) ∣ (u : Int)-v := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, e]

structure FreeSquare (b e n X : Nat) (A : Int) : Prop where
  room : b^(n+n) ≤ X
  drift : ∃ d : Nat, (d : Int) = ↑(b^n : Nat) - ↑((b-1)*n) - A ∧
    ∀ y : Nat, y < b^(n+n) →
      step b e (X-b^(n+n)+y) = X-b^(n+n)+step b d y

/-- The congruence follows from the drift at a single point Y-P². -/
theorem FreeSquare.residue (B : FreeSquare b e h Y A)
    (hb : 2 ≤ b) (hd : m ∣ b-1) :
    (m : Int) ∣ (Y : Int)+e+A-2 := by
  have room := B.room
  obtain ⟨c,hc,drift⟩ := B.drift
  have at0 := drift 0 (Nat.pow_pos (by omega))
  simp only [Nat.one_mul, Nat.zero_add, Nat.add_zero, step, digits_zero] at at0
  have here : c%m = ((Y-b^(h+h))+e)%m := by
    rw [show c = digits b (Y-b^(h+h))+e by omega, ← Nat.mod_add_mod,
      ← Nat.mod_mod_of_dvd (digits b _) hd, digits_mod hb, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]
  have low := cast_dvd here.symm
  have pp := cast_dvd (radix_pow_mod hb hd (h+h))
  have p := cast_dvd (radix_pow_mod hb hd h)
  have dh := Int.ofNat_dvd.mpr (Nat.dvd_mul_right_of_dvd hd h)
  have diff : (Y : Int)+e+A-2 =
      ((↑(Y-b^(h+h)+e : Nat) : Int) - c) + (↑(b^(h+h) : Nat)-(↑(1:Nat) : Int)) +
      (↑(b^h : Nat)-(↑(1:Nat) : Int)) - ↑((b-1)*h) := by omega
  rw [diff]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_add low pp) p) dh

theorem FreeSquare.entry (B : FreeSquare b e h Y A)
    (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : 0 < m)
    (ht : τ < b^h) (hw : w < b^h) :
    (Y-τ*b^h-1-w+e)%m = entryPhase m A τ w %m := by
  have room := B.room
  have l := B.residue hb hd
  have c := cast_dvd (show (τ*b^h)%m = τ%m by
    rw [← Nat.mul_mod_mod, radix_pow_mod hb hd, Nat.mul_mod_mod, Nat.mul_one])
  have z := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    (entryPhase_eq hm A τ w))
  rw [Nat.pow_add] at room
  have le := Nat.mul_le_mul_right (b^h) (show τ+1 ≤ b^h from ht)
  rw [Nat.succ_mul] at le
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod, Int.ofNat_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have he : (↑(Y-τ*b^h-1-w+e : Nat) : Int) - entryPhase m A τ w =
      ((Y : Int)+e+A-2) - (↑(τ*b^h : Nat)-(τ : Int)) -
      ((entryPhase m A τ w : Int)+τ+w+A-1) := by omega
  rw [he]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_sub (Int.dvd_sub l c) z)

theorem BridgeBoundary.square (B : BridgeBoundary b e d0 h Y A)
    (hb : 2 ≤ b) (room : b^(h+h) ≤ Y) : FreeSquare b e h Y A := by
  obtain ⟨d,hc,move⟩ := B.drifts 0 (by omega)
  exact ⟨room,d,by simpa using hc,by simpa using move⟩

theorem BridgeBoundary.residue (B : BridgeBoundary b e d0 h Y A)
    (hb : 2 ≤ b) (hd : m ∣ b-1) (room : b^(h+h) ≤ Y) :
    (m : Int) ∣ (Y : Int)+e+A-2 :=
  (B.square hb room).residue hb hd

theorem BridgeBoundary.entry (B : BridgeBoundary b e d0 h Y A)
    (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : 0 < m) (room : b^(h+h) ≤ Y)
    (ht : τ < b^h) (hw : w < b^h) :
    (Y-τ*b^h-1-w+e)%m = entryPhase m A τ w %m :=
  (B.square hb room).entry hb hd hm ht hw

/-- The family depends only on the rectangle, coefficient and orbit, and
is independent of the level, boundary, drift and two starting points. -/
theorem rectangle_family (m η T W : Nat) (A : Int) :
    ∃ (M : Nat) (τ w : Fin M → Nat), ∀ l r,
      (∃ i, τ i = l ∧ w i = r) ↔
        1 ≤ l ∧ l ≤ T ∧ r ≤ W ∧ SameCycle m (entryPhase m A l r) η := by
  classical
  let pairs := (List.range (T+1)).flatMap fun l => (List.range (W+1)).map fun r => (l,r)
  let good (p : Nat × Nat) : Prop := 1 ≤ p.1 ∧ SameCycle m (entryPhase m A p.1 p.2) η
  let fs := pairs.filter fun p => decide (good p)
  refine ⟨fs.length, fun i => (fs.get i).1, fun i => (fs.get i).2, ?_⟩
  intro l r
  have he : (l,r) ∈ fs ↔ 1 ≤ l ∧ l ≤ T ∧ r ≤ W ∧ SameCycle m (entryPhase m A l r) η := by
    simp [fs, pairs, List.mem_flatMap, List.mem_map, good, Nat.lt_succ_iff, and_assoc, and_comm, and_left_comm]
  rw [← he]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact fs.get_mem i
  · intro mem
    obtain ⟨i, hit⟩ := List.get_of_mem mem
    exact ⟨i, congrArg Prod.fst hit, congrArg Prod.snd hit⟩

/-- Hitting a bounded window at the end of the final square. This predicate
does not mention a target phase, a table or the construction of Y. -/
def EarlyHit (b e P Y T W x : Nat) : Prop :=
  ∃ l r t : Nat, 1 ≤ l ∧ l ≤ T ∧ r ≤ W ∧ term b e x t = Y-l*P-1-r

/-- On one placement, every path from this cycle which reaches the
window visits the very same position. The time of the hit can vary. -/
theorem early_rectangle (hb : 3 ≤ b) (e η T W : Nat) (A : Int)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hu : 0 < u) (h0 : Nat) :
    ∃ d0 : Nat, e < d0 ∧ ∀ H0 : Nat, ∃ h Y z : Nat,
      H0 < h ∧ h%u = h0%u ∧ b*b^(h+h) ≤ Y ∧ BridgeBoundary b e d0 h Y A ∧
      z < b^h ∧ T < b^h ∧ W < b^h ∧ ∀ x : Nat,
      SameCycle m (x+e) η → EarlyHit b e (b^h) Y T W x →
        ∃ t, term b e x t = Y+z := by
  obtain ⟨M, τ, w, spec⟩ := rectangle_family m η T W A
  have entries (i : Fin M) := (spec (τ i) (w i)).mp ⟨i,rfl,rfl⟩
  let q := T+4*M+4
  have hb2 : 2 ≤ b := by omega
  have size := pow_grows hb2 q
  have hd : m ∣ b-1 := hD ▸ Nat.dvd_mul_left _ _
  have ht (i) : 1 ≤ τ i ∧ τ i+4*M+4 ≤ b^q := by
    have h := entries i
    unfold q at *
    omega
  obtain ⟨ℓ,k,d0,_,_,_,_,after,place⟩ := finite_bridge hb e A hD hm hu h0
    (by unfold q at *; omega : 4*M+4 ≤ b^q) ht (w:=w) (fun i => (entries i).2.2.2)
  refine ⟨d0,after,?_⟩
  intro H0
  obtain ⟨h,Y,z,hh,hmod,hY,B,hz,_,merge⟩ := place (H0+T+W)
  have hp := pow_grows hb2 h
  have room : b^(h+h) ≤ Y := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hY
  refine ⟨h,Y,z,by omega,hmod,hY,B,hz,by omega,by omega,?_⟩
  rintro x orbit ⟨l,r,t,hl,hl',hr,hit⟩
  have phase : SameCycle m (entryPhase m A l r) η := by
    have adj : (term b e x t + e)%m = entryPhase m A l r %m := by
      rw [hit]
      exact B.entry hb2 hd (by omega) room (by omega) (by omega)
    exact (SameCycle.of_mod adj).symm.trans (((SameCycle.of_term hb2 hd e x t).symm).trans orbit)
  obtain ⟨i,rfl,rfl⟩ := (spec l r).mpr ⟨hl,hl',hr,phase⟩
  exact ⟨t+(bridgeLength b α M q ℓ + k i), by rw [term_add, hit, merge i]⟩

/-- The physical input for a pair of starts. The window and progression are
fixed before d0 is chosen. The lower bound for h may depend on d0. -/
def BoundedEntrance (b e x y : Nat) : Prop :=
  ∃ (A : Int) (T W u h0 : Nat), 0 < u ∧
    ∀ d0 : Nat, e < d0 → ∃ H0 : Nat, ∀ h Y : Nat,
      H0 < h → h%u = h0%u → b*b^(h+h) ≤ Y → BridgeBoundary b e d0 h Y A →
        EarlyHit b e (b^h) Y T W x ∧ EarlyHit b e (b^h) Y T W y

theorem BoundedEntrance.meet (E : BoundedEntrance b e x y) (hb : 3 ≤ b)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (cycle : SameCycle m (x+e) (y+e)) :
    Meet b e x y := by
  obtain ⟨A,T,W,u,h0,hu,hit⟩ := E
  obtain ⟨d0,after,place⟩ := early_rectangle hb e (y+e) T W A hD hm hu h0
  obtain ⟨H0,late⟩ := hit d0 after
  obtain ⟨h,Y,z,hh,hmod,hY,B,_,_,_,merge⟩ := place H0
  obtain ⟨hx,hy⟩ := late h Y hh hmod hY B
  obtain ⟨t,ht⟩ := merge x cycle hx
  obtain ⟨s,hs⟩ := merge y (SameCycle.refl _ _) hy
  exact ⟨t,s,ht.trans hs.symm⟩

/-- All bases at least three. Only the nonzero identical residues require
entrance estimates. The zero cycle is supplied by the aligned theorem. -/
theorem exact_of_entrance (hb : 3 ≤ b) (hD : b-1 = 2^α*m) (hm : m%2 = 1)
    (paths : ∀ x y, Permitted e x → Permitted e y →
      (x+e)%(b-1) = (y+e)%(b-1) → (x+e)%(b-1) ≠ 0 → BoundedEntrance b e x y) :
    ExactCycles b m e := by
  apply (equalResidue_iff (by omega : 2 ≤ b) hD).mpr
  intro x y hx hy he hn
  apply (paths x y hx hy he hn).meet hb hD hm
  have hd : m ∣ b-1 := hD ▸ Nat.dvd_mul_left _ _
  exact SameCycle.of_mod (by rw [← Nat.mod_mod_of_dvd (x+e) hd, he, Nat.mod_mod_of_dvd _ hd])

end Classification.General

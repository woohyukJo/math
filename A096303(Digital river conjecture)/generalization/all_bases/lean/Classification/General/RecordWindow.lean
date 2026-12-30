import Classification.General.FlatGrowth

/-!
Extract a sequence of increasingly fine measurements from actual first
hits. Each measurement records a time cell, an interior spatial cell
and the exact path witnessing the observed growth.
-/

namespace Classification.General

open Mass ExtremalCell CoarseExtremal CellPrice AlignedPrice

variable {b H lo hi τ w M P Q D V t level a : Nat} {A : Int} {z : Weight}
  {x : Nat → Nat}

def PortionHit.grid (hit : PortionHit b A (b^H) lo hi x τ w)
    (hb : 2 ≤ b) (hz : z.Valid) : Grid :=
  bernoulli z b H hz (by omega) (fun j => cumulative z b H (portionRecord (b^H) lo hi x j))
    (fun h _ => cumulative_mono hz (by omega) (hit.record_mono h) (hit.record_bound _))

structure RecordWindow (b : Nat) (A : Int) (z : Weight) (M P Q D V t : Nat) where
  base : 3 ≤ b
  weight : z.Valid
  positive : 0 < P
  H : Nat
  lo : Nat
  hi : Nat
  τ : Nat
  w : Nat
  x : Nat → Nat
  hit : PortionHit b A (b^H) lo hi x τ w
  h : Nat
  i : Nat
  u : Nat
  k : Nat
  focus : Focus b A z H (portionRecord (b^H) lo hi x) D V t (i*b^h) h i u k
  inside : Cell (hit.grid (by omega) weight) (i*b^h) h
  high : High (hit.grid (by omega) weight) P Q (i*b^h) h
  cap : Y (hit.grid (by omega) weight) (i*b^h) h ≤ M*X (hit.grid (by omega) weight) (i*b^h) h
  flat : Flat (hit.grid (by omega) weight) (t+1) t (i*b^h) h

namespace RecordWindow

variable (R : RecordWindow b A z M P Q D V t)

abbrev f := portionRecord (b^R.H) R.lo R.hi R.x
abbrev grid := R.hit.grid (Nat.le_trans (by decide : 2 ≤ 3) R.base) R.weight
abbrev start := R.i*b^R.h
abbrev value (v : Nat) := cumulative z b R.H (R.f v)
abbrev mass := X R.grid R.start R.h
abbrev gain := Y R.grid R.start R.h

include R in
theorem base2 : 2 ≤ b := Nat.le_trans (by decide : 2 ≤ 3) R.base
theorem order : R.k ≤ R.h := R.focus.core.fits.level
theorem depth : t ≤ R.h := Nat.le_trans R.focus.depth R.order
theorem start_le : R.f R.start ≤ R.u := R.focus.core.fits.left
theorem stop_le : R.u+b^R.k ≤ R.f (R.start+b^R.h) := R.focus.core.fits.right
theorem full : R.u+b^R.k ≤ b^R.H := Nat.le_trans R.stop_le (R.hit.record_bound _)
theorem inc_pos : 0 < R.mass := R.inside.pos
theorem mass_le : increment z b R.H R.u R.k ≤ M * R.mass := by
  have below := cumulative_mono R.weight (by have := R.base; omega) R.start_le
    (by have := R.full; omega : R.u ≤ b^R.H)
  have above := cumulative_mono R.weight (by have := R.base; omega) R.stop_le
    (R.hit.record_bound _)
  apply Nat.le_trans _ R.cap
  change cumulative z b R.H (R.u+b^R.k) - cumulative z b R.H R.u ≤
    cumulative z b R.H (R.f (R.start+b^R.h)) - cumulative z b R.H (R.f R.start)
  omega

end RecordWindow
/-- No cap or regularity hypothesis on the first-hit paths. A repeated
strict excess of P/Q on a fixed cell is sufficient. The conclusion retains
the exact witnesses in the original sequence for any phase restrictions. -/
theorem extract_windows {H lo hi τ w : Nat → Nat} {x : Nat → Nat → Nat}
    (hb : 3 ≤ b) (hz : z.Valid) (hp : 0 < P)
    (deep : ∀ d, ∃ N, ∀ n ≥ N, d ≤ H n)
    (hits : ∀ n, PortionHit b A (b^(H n)) (lo n) (hi n) (x n) (τ n) (w n))
    (ha : a < b^level)
    (large : OftenHigh (fun n => (hits n).grid (by omega) hz) P Q level a) :
    ∃ (M D V : Nat) (σ : Nat → Nat) (R : ∀ t, RecordWindow b A z M P Q D V t),
      (∀ i j, i < j → σ i < σ j) ∧
      (∀ t, (R t).H = H (σ t) ∧ (R t).lo = lo (σ t) ∧ (R t).hi = hi (σ t) ∧
        (R t).x = x (σ t)) := by
  obtain ⟨rec',real⟩ := actual_records (by omega : 2 ≤ b) deep hits
  obtain ⟨M,D,V,p,_,_,diag,get⟩ := real.focused hb hz rec' ha hp large
  let σ := fun t => (p t).sample
  have one (t) : ∃ R : RecordWindow b A z M P Q D V t,
      R.H = H (σ t) ∧ R.lo = lo (σ t) ∧ R.hi = hi (σ t) ∧ R.x = x (σ t) := by
    obtain ⟨i,u,k,focus⟩ := get t
    have sel := diag.selected t
    have pos := focus.aligned
    rw [pos] at focus sel
    exact ⟨⟨hb,hz,hp,_,_,_,_,_,_,hits (σ t),(p t).height,i,u,k,focus,
      sel.inside.cell,sel.high,sel.cap,sel.flat⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨M,D,V,σ,fun t => Classical.choose (one t),diag.increasing,
    fun t => Classical.choose_spec (one t)⟩

end Classification.General

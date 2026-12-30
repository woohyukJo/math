import Classification.General.SelectedBand
import Classification.General.SelectedTiming

/-!
BernoulliLines (4), in the form needed for exact first passages. Every
repeated strict excess of a positive rational threshold on any fixed
aligned time interval is attained or exceeded by a line realized by
actual exact portions with the prescribed phases. There is no separate
assumption about mass increments, growth or uniform convergence.
-/

namespace Classification.General
open Mass CoarseExtremal LinePortion ExtremalCell

variable {b P Q level s t p₀ : Nat} {A : Int} {z : Weight}
  {H lo hi τ w : Nat → Nat} {x : Nat → Nat → Nat} {allow : Int → Prop}

/-- L^v z^(c-A), represented by an unreduced positive integer pair. -/
def lineRate (b : Nat) (z : Weight) (A c v : Int) : LinePrice.Rate :=
  (LinePrice.Rate.pow ⟨geom z b,z.q^(b-1)⟩ v).mul ((LinePrice.weight z).pow (c-A))

theorem attained_price (hb : 3 ≤ b) (hz : z.Valid) (hp : 0 < P)
    (deep : ∀ k, ∃ N, ∀ n ≥ N, k ≤ H n)
    (hits : ∀ n, PortionHit b A (b^(H n)) (lo n) (hi n) (x n) (τ n) (w n))
    (phase : ∀ n, ∃ p, allow p ∧ PortionPhase b A (lo n) (hi n) (x n) p)
    (rotate : ∀ p, p₀ ≤ p → Matched.Rotates (b^p) allow)
    {i : Nat} (hi' : i < b^level)
    (high : OftenHigh (fun n => (hits n).grid (by omega) hz) P Q level i) :
    ∃ c v, Realizes b c v allow ∧
      P*(lineRate b z A c v).den ≤ Q*(lineRate b z A c v).num := by
  obtain ⟨M,D,V,σ,W,_,link⟩ := extract_windows hb hz hp deep hits hi' high
  have tags (n) : (W n).Phased allow := by
    obtain ⟨_,hl,hr,eq⟩ := link n
    unfold RecordWindow.Phased
    rw [hl,hr,eq]
    exact phase (σ n)
  obtain ⟨L,bound⟩ := SelectedLine.extract (r:=⟨b,0,0,0,0,0⟩) W
  exact ⟨L.coefficient,L.exponent,(L.aligned tags).realizes_after hb rotate,bound⟩

/-- Successive cuts on a fixed mesh of b^level pieces. Different first
hits can have different, arbitrarily large, refinement depths. -/
theorem bernoulli_lines (hb : 3 ≤ b) (hz : z.Valid) (hp : 0 < P)
    (deep : ∀ k, ∃ N, ∀ n ≥ N, k ≤ H n)
    (hits : ∀ n, PortionHit b A (b^(H n)) (lo n) (hi n) (x n) (τ n) (w n))
    (phase : ∀ n, ∃ p, allow p ∧ PortionPhase b A (lo n) (hi n) (x n) p)
    (rotate : ∀ p, p₀ ≤ p → Matched.Rotates (b^p) allow)
    (hs : s < t) (ht : t ≤ b^level)
    (high : ∀ N, ∃ n ≥ N,
      let f := portionRecord (b^(H n)) (lo n) (hi n) (x n)
      let mass := cumulative z b (H n)
      let U := s*b^(H n-level)
      let V := t*b^(H n-level)
      P*(mass V-mass U) < Q*(mass (f V)-mass (f U))) :
    ∃ c v, Realizes b c v allow ∧
      P*(lineRate b z A c v).den ≤ Q*(lineRate b z A c v).num := by
  have hb2 : 2 ≤ b := by omega
  let g := fun n => (hits n).grid hb2 hz
  have often : ∀ N, ∃ n ≥ N, ∃ i, s ≤ i ∧ i < t ∧ HighAt (g n) P Q level i := by
    intro N
    obtain ⟨n₀,fit⟩ := deep level
    obtain ⟨n,hn,h⟩ := high (N+n₀)
    have hl := fit n (by omega)
    let step := b^(H n-level)
    let u := fun i => cumulative z b (H n) (i*step)
    let v := fun i => cumulative z b (H n)
      (portionRecord (b^(H n)) (lo n) (hi n) (x n) (i*step))
    have mono (i j : Nat) (le : i ≤ j) (last : j ≤ t) : u i ≤ u j := by
      exact cumulative_mono hz (by omega : 0 < b) (Nat.mul_le_mul_right step le)
        (LevelPair.lift_le hl (Nat.le_trans last ht))
    obtain ⟨i,left,right,large⟩ := LinePrice.ratio_step (P:=P) (Q:=Q) u v hs mono h
    refine ⟨n,by omega,i,left,right,?_⟩
    simp only [u,v,Nat.succ_mul] at large
    exact large
  obtain ⟨i,_,lt,above⟩ := LinePrice.often_one (test:=fun n i => HighAt (g n) P Q level i) often
  exact attained_price hb hz hp deep hits phase rotate (Nat.lt_of_lt_of_le lt ht) above

/-- The interface to the finite timing tests depends only on which
line coefficients are possible, independently of the chosen weights. -/
theorem selected_of_lines {q : Request} {d a : Int}
    (hb : 3 ≤ q.b) (rotate : ∀ p, p₀ ≤ p → Matched.Rotates (q.b^p) allow)
    (lower : ∀ c v, Realizes q.b c v allow → LinePrice.Permitted q d a c v) :
    SelectedBounds q d a A allow :=
  fun phase L => lower _ _ ((L.aligned phase).realizes_after hb rotate)

end Classification.General

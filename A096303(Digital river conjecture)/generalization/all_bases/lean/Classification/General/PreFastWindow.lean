import Classification.General.PreFastBand

/-! The second physical cell shadows the canonical signed launch
through its first observation. Any remaining steps fit in the
bounded lead allowance. Even a partially stopped ordinary portion
stays below 3B. -/
namespace Classification.General.PreFast
open Matched

variable {b a g k L j t hi T W : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

def trace (b a k : Nat) (x : Nat → Nat) :=
  PreNext.extend b (k+1) a 0 (localHeight b k x)

theorem signed (hb : 2 ≤ b) (start : Band b k x)
    (norm : Chart.Normal b a ⟨b^k,x (b^k)⟩ p) :
    PreNext.Launch b a k ((2:Int)^(b^k)*p) (trace b a k x) := by
  have seed : PreNext.Run b (k+1) a 0 (localHeight b k x) := by intro j lt; omega
  exact ⟨local_normal hb norm,start.1,start.2,seed.extend _⟩

theorem agree (hb : 2 ≤ b) (path : ExactPortion b a (b^k) hi x)
    (start : Band b k x) (norm : Chart.Normal b a ⟨b^k,x (b^k)⟩ p)
    (stop : b^k+t ≤ hi) (le : t ≤ b^k)
    (before : ∀ j < t, trace b a k x j < ↑(b^(k+1):Nat)) :
    localHeight b k x t=trace b a k x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega) (by omega) (fun j lt => before j (by omega))
    have prior := before t (by omega)
    rw [shifted hb path (by omega) (by omega) (by omega),prev,
      (signed hb start norm).steps _ le]

private theorem after (s : PreNext.Stage b a allow T W k)
    (path : ExactPortion b a (b^k) hi x) (beginAt : b^k ≤ j) (stop : j ≤ hi)
    (span : hi-j ≤ T) (gain : x j ≤ 2*b^(k+1)+W+PreNext.jump b a k) :
    x hi ≤ 2*b^(k+1)+PreNext.entry k := by
  have size := s.sizes
  have hb := s.base
  have room : 3*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound (i : Nat) (l : j ≤ i) (u : i ≤ hi) :
      x i ≤ 2*b^(k+1)+W+PreNext.jump b a k+(i-j)*PreNext.jump b a k := by
    induction i with
    | zero => rw [show 0=j by omega]; omega
    | succ i ih =>
      by_cases eq : i+1=j
      · rw [eq]; omega
      have prev := ih (by omega) (by omega)
      have := Nat.mul_le_mul_right (PreNext.jump b a k) (by omega : i-j ≤ T)
      have step := path.growth s.hb (by omega) u (by omega : x i < b^(k+2))
      rw [Int.toNat_ofNat] at step
      rw [show i+1-j=i-j+1 by omega,Nat.succ_mul (i-j)]
      omega
  have := bound hi stop (Nat.le_refl _)
  have := Nat.mul_le_mul_right (PreNext.jump b a k) span
  omega

theorem through (s : PreNext.Stage b a allow T W k)
    (path : ExactPortion b a (b^k) hi x) (start : Band b k x)
    (ok : allow p) (norm : Chart.Normal b a ⟨b^k,x (b^k)⟩ p)
    (left : b^k ≤ hi) (right : hi ≤ 2*b^k) :
    x hi ≤ 2*b^(k+1)+PreNext.entry k := by
  have launch := signed s.hb start norm
  have tag := s.rot (b^k) (Nat.dvd_refl _) p ok
  let z := trace b a k x
  let t := hi-b^k
  have time : t ≤ b^k := by unfold t; omega
  have last : b^k+t=hi := by unfold t; omega
  by_cases high : ∃ j ≤ t, ↑(b^(k+1):Nat) ≤ z j
  · obtain ⟨u,le,hit⟩ := high
    have sizes := s.sizes
    have init : (z 0).toNat < b^(k+1) := by
      have : z 0 ≤ ↑(PreNext.entry k) := launch.high
      omega
    obtain ⟨j,_,limit,got,prior⟩ := WidePrice.crossing (x:=PreNext.nat z)
      (Nat.zero_le u) init (by unfold PreNext.nat; omega)
    have steps : PreNext.Run b (k+1) a j z := fun v l => launch.steps v (by omega)
    have early (i : Nat) (li : i < j) : z i < ↑(b^(k+1):Nat) := by
      have := prior i (Nat.zero_le _) li
      unfold PreNext.nat at this
      omega
    have small := launch.high
    have top := s.hit (m:=k+1) (z:=z) (by omega)
      (Int.le_trans small (Int.ofNat_le.mpr (by omega))) tag launch.normal steps
      (by omega) early (by unfold PreNext.nat at got; omega)
    have current := agree s.hb path start norm (t:=j) (by omega) (by omega) early
    change localHeight b k x j=z j at current
    unfold localHeight at current
    exact after (j:=b^k+j) s path (by omega) (by omega) (by omega) (by omega)
  have low (i : Nat) (li : i ≤ t) : z i < ↑(b^(k+1):Nat) :=
    Int.lt_of_not_ge (fun bad => high ⟨i,li,bad⟩)
  have current := agree s.hb path start norm (Nat.le_of_eq last) time
    (fun i li => low i (Nat.le_of_lt li))
  have := low t (Nat.le_refl _)
  change localHeight b k x t=z t at current
  rw [localHeight,last] at current
  omega

end Classification.General.PreFast

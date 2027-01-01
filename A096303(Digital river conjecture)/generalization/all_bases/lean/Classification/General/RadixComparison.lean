import Classification.General.RadixSweep

/-! One comparison interface for all remaining nonzero cycles. The same fixed peak estimates control every sufficiently large choice of the endpoint allowance. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

theorem Places.improve {P Q : Nat → Nat → Prop} (applyTo : Places b e m A P) (hb : 3≤b)
    (step : ∀ d, e<d → ∃ H, ∀ h Y, H<h → BridgeBoundary b e d h Y A → P h Y → Q h Y) :
    Places b e m A Q := by
  rcases applyTo with ⟨u,h₀,pos,go⟩|⟨K,T,W,C,large,exit,control⟩
  · refine .inl ⟨u,h₀,pos,?_⟩
    intro d hd
    obtain ⟨n,source⟩ := go d hd
    obtain ⟨r,target⟩ := step d hd
    exact ⟨n+r,fun h Y hh key size edge =>
      target h Y (by omega) edge (source h Y (by omega) key size edge)⟩
  exact .inr ⟨K,T,W,C,large,exit,control.lift (by omega) (by omega) step⟩

def Together (c : Orbit b) (plan : Plan) (A : Int) (L g N M e x y k T W h Y : Nat) :=
  Sweep c plan A L g N M e h Y x k T W ∧ Sweep c plan A L g N M e h Y y k T W

def Supply (c : Orbit b) (plan : Plan) (A : Int) (L g N e m : Nat) :=
  ∀ x y, Pair c e x y → ∀ k<c.len, (2^k*c.seed+(x+e))%(b-1)=0 →
    (2^k*c.seed+(y+e))%(b-1)=0 → ∀ M₀, ∃ M≥M₀, ∃ T W,
      Places b e m A (Together c plan A L g N M e x y k T W)

structure Estimates (c : Orbit b) (plan : Plan) (A : Int) (L g N : Nat) : Prop where
  price : Price.Facts c L g
  enough : Run.Blocked c L (Price.marked c L g) N
  peaks : plan.Peaks c
  delay : ∃ H, ∀ h≥H, Delays c plan A L g N h

theorem Estimates.inputs (a : Estimates c plan A L g N)
    (s : Supply c plan A L g N e m) : Inputs c m e := by
  obtain ⟨M₀,high⟩ := a.peaks.prepare A
  obtain ⟨H,delays⟩ := a.delay
  refine ⟨_,L,N,a.enough,?_⟩
  intro x y pair k hk p q
  obtain ⟨M,large,T,W,places⟩ := s x y pair k hk p q M₀
  refine ⟨A,T,W,places.improve c.base ?_⟩
  intro d _
  refine ⟨H+M+entryCutoff b d x A+entryCutoff b d y A,?_⟩
  intro h Y hh edge both
  have ready := high M large h (by omega)
  exact ⟨both.1.passage a.price ready (delays h (by omega)) edge pair.left (by omega) p,
    both.2.passage a.price ready (delays h (by omega)) edge pair.right (by omega) q⟩

def Comparison (c : Orbit b) (m e : Nat) :=
  ∃ plan A L g N, Estimates c plan A L g N ∧ Supply c plan A L g N e m

theorem from_comparisons (hb : 257≤b) (eq : b-1=2^α*m) (hm : m%2=1)
    (data : ∀ c : Orbit b, c.len≤m → Comparison c m e) : ExactCycles b m e := by
  apply from_passages hb eq hm
  intro c size
  obtain ⟨_,_,_,_,_,a,s⟩ := data c size
  exact a.inputs s

end Classification.General.Radix

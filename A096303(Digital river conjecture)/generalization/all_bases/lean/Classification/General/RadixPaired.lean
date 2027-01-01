import Classification.General.RadixDepart

/-! Sufficient comparisons for an arbitrary nonzero cycle. No physical starting points occur in the pair of local portions to be estimated. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open Chart

def PairTest (c : Orbit b) (plan : Plan) (A : Int) (L g N M h : Nat) :=
  ∀ j, 3≤j → j≤N+2 → ∀ i<c.groups,
    let r := Price.next c i
    let p := Price.next c r
    Physical.Pre.Fast b (Price.fee c L g i) (c.Group r) →
    ∀ T w u, j*b^(h-1)<T → T≤plan.deadline c A j r*b^(h-1)+h^3 →
      T<b^h → w≤(b-1)*h+(A+j).natAbs → (b-1)*h+h≤u →
      Approach c A h j r T w → Departure c A h j p T w u →
      plan.early b h (j-1) p u ∨ plan.near b h M (j-1) p u

theorem PairTest.filter (test : PairTest c plan A L g N M h)
    (ready : Ready c plan A h M) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) : Filter c plan A L g N M e h Y x k := by
  intro j lo hi miss z past timely pass
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j≠0)
  obtain ⟨t,u,next,left,right⟩ := miss
  have high : (b-1)*h+h≤u := Nat.le_of_not_gt fun h => left (plan.small c.base h _ _)
  obtain ⟨eq,exit⟩ := z.depart ready edge phase next high
  have low := past z.t z.u z.entry
  rw [if_neg (by omega : j+1≠2),Site.time,Nat.add_sub_cancel_left] at low
  have first := z.approach edge ready.height phase
  have step := test (j+1) lo hi (z.index k%c.groups) (Nat.mod_lt _ c.positive) pass
  rw [← z.pre_group,z.following] at step
  rw [eq] at left right
  exact (step _ _ _ low timely z.time_lt (z.bounds edge c.base) high first exit).elim left right

def SelectedTests (c : Orbit b) (plan : Plan) (A : Int) (L g N e m : Nat) :=
  ∀ M₀, ∃ M≥M₀, Places b e m A (fun h _ => PairTest c plan A L g N M h)

theorem SelectedTests.selection (sel : SelectedTests c plan A L g N e m)
    (peaks : plan.Peaks c) : Selection c plan A L g N e m := by
  obtain ⟨N₀,prepare⟩ := peaks.prepare A
  intro x y pair k hk px py M₀
  obtain ⟨M,large,place⟩ := sel (N₀+M₀)
  refine ⟨M,by omega,place.improve c.base ?_⟩
  intro d _
  refine ⟨M,?_⟩
  intro h Y hh edge source
  have ready := prepare M (by omega) h (by omega)
  exact ⟨PairTest.filter source ready edge px,PairTest.filter source ready edge py⟩

structure Criteria (c : Orbit b) (plan : Plan) (A : Int) (L g N e m : Nat) : Prop where
  gate : Gate c plan A N
  prices : Price.Facts c L g
  length : Run.Blocked c L (Price.marked c L g) N
  delay : ∃ H, ∀ h≥H, Delays c plan A L g N h
  tests : SelectedTests c plan A L g N e m

theorem Criteria.comparison (a : Criteria c plan A L g N e m) : Comparison c m e :=
  comparison_of_gate a.gate a.prices a.length a.delay (a.tests.selection a.gate.peaks)

def ComparisonInputs (b e m : Nat) :=
  ∀ c : Orbit b, c.len≤m → ∃ plan A L g N, Criteria c plan A L g N e m

theorem ComparisonInputs.classify (a : ComparisonInputs b e m) (base : 257≤b)
    (eq : b-1=2^α*m) (odd : m%2=1) : ExactCycles b m e := by
  apply from_comparisons base eq odd
  intro c size
  obtain ⟨_,_,_,_,_,v⟩ := a c size
  exact v.comparison

end Classification.General.Radix

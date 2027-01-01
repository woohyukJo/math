import Classification.General.RadixPlan

/-! Peak bounds imply all late-hold estimates at one common height. The earlier-clock exclusions are needed only for surviving groups. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

def Plan.Peaks (plan : Plan) (c : Orbit b) :=
  ∀ i<c.groups, plan.floor i≤↑(b-1:Nat) ∧ ∃ K, LinearPeak b (plan.floor i) K (c.Group i)

theorem Plan.Peaks.prepare (a : plan.Peaks c) (A : Int) :
    ∃ M₀, ∀ M≥M₀, ∀ h≥M, Ready c plan A h M := by
  have one (i : Fin c.groups) : ∃ M, ∀ h≥M, Late c i.val (plan.floor i.val) h M := by
    obtain ⟨cap,_,peak⟩ := a i i.isLt
    exact Orbit.late peak cap
  obtain ⟨n,fit⟩ := fin_bound (fun i => Classical.choose (one i))
  obtain ⟨r,rev⟩ := eventual_reverse_bounds c.base A (k:=1) (by decide)
  refine ⟨n+r+c.len+A.natAbs+b,?_⟩
  intro M large h height
  have bound := rev h (by omega)
  rw [Nat.div_one] at bound
  refine ⟨by omega,height,Nat.lt_of_le_of_lt (by omega) (pow_grows (Nat.le_refl 2) h),
    bound.1,bound.2,?_⟩
  intro i hi A' q lo f p price late le small seg ok phase
  have cap := fit ⟨i,hi⟩
  exact Nat.le_trans (Classical.choose_spec (one ⟨i,hi⟩) h (Nat.le_trans cap (by omega))
    price late le small seg ok phase) (Nat.mul_le_mul_right h (Nat.le_trans cap (by omega)))

def Survives (c : Orbit b) (L g i j : Nat) :=
  ∀ t<j-2, Price.Miss c L g ((i+t)%c.groups)

def Delays (c : Orbit b) (plan : Plan) (A : Int) (L g N h : Nat) :=
  ∀ j, 2≤j → j<N+2 → ∀ i<c.groups, Survives c L g i j →
    SiteTiming.Delay b (A+j) (c.Group (Price.next c i)) (plan.right j (Price.next c i))
      (plan.deadline c A j (Price.next c i)) h (h^3+1)

theorem Run.Segment.survives (seq : Run.Segment c L (Price.marked c L g) S (j-2)) :
    Survives c L g (S%c.groups) j := by
  intro t lt
  rw [Nat.mod_add_mod]
  exact Price.missed (seq t lt)

end Classification.General.Radix

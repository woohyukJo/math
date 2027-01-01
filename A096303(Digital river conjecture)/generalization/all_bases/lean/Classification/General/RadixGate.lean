import Classification.General.RadixCapture
import Classification.General.RadixComparison

/-! Reduce all physical estimates to standard comparison data and a simultaneous filter on the last holds of blocks three and above. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

open Classification.General.Launch Physical
variable {I : Nat}

variable {t' u' : Nat}

def Filter (c : Orbit b) (plan : Plan) (A : Int) (L g N M e h Y x k : Nat) :=
  ∀ j, 3≤j → j≤N+2 → Outside c plan A M e h Y x k (j-1) →
    ∀ z : Site b e h Y x A j, Beyond b e h Y x A j z.time → InTime plan c k z →
      Price.Miss c L g (z.index k%c.groups)

def Joint (c : Orbit b) (plan : Plan) (A : Int) (L g N M e x y k h Y : Nat) :=
  Filter c plan A L g N M e h Y x k ∧ Filter c plan A L g N M e h Y y k

def Selection (c : Orbit b) (plan : Plan) (A : Int) (L g N e m : Nat) :=
  ∀ x y, Pair c e x y → ∀ k<c.len, (2^k*c.seed+(x+e))%(b-1)=0 →
    (2^k*c.seed+(y+e))%(b-1)=0 → ∀ M₀, ∃ M≥M₀,
      Places b e m A (Joint c plan A L g N M e x y k)

structure Gate (c : Orbit b) (plan : Plan) (A : Int) (N : Nat) : Prop where
  peaks : plan.Peaks c
  widths : Widths c plan A N
  narrow : ∀ i<c.groups, plan.left 1 i≤1
  cap : A≤↑((b+2)/3:Nat)
  common : Classification.General.Launch.Early b A (AllPhases c.asRow)
  first : ∃ H, ∀ h≥H, FirstDelay c plan A h
  lists : ∃ H, ∀ h≥H, ListDelay c plan A h

theorem Gate.supply (a : Gate c plan A N) (sel : Selection c plan A L g N e m) :
    Supply c plan A L g N e m := by
  have base := a.widths.base
  obtain ⟨n,ready⟩ := a.peaks.prepare A
  obtain ⟨F,first⟩ := a.first
  obtain ⟨_,lists⟩ := a.lists
  obtain ⟨B,T,W,cap⟩ := capture base a.cap a.peaks lists
  obtain ⟨D,I,V,kit⟩ := a.common.delay_plan base a.widths.high
    (p₀:=0) (fun p _ => all_rotate c.asRow (b^p))
  intro x y pair k hk px py M₀
  obtain ⟨M,large,place⟩ := sel x y pair k hk px py (M₀+n)
  refine ⟨M,by omega,T,W,place.improve c.base ?_⟩
  intro d _
  refine ⟨F+B+24+M+delayCutoff b D+entryCutoff b d x A+entryCutoff b d y A,?_⟩
  intro h Y high edge both
  have timing := ready M (by omega) h (by omega)
  have go {z : Nat} (ok : Permitted e z) (phase : (2^k*c.seed+(z+e))%(b-1)=0)
      (cut : entryCutoff b d z A<h) (test : Filter c plan A L g N M e h Y z k) :
      Sweep c plan A L g N M e h Y z k T W := by
    refine ⟨fun _ lo hi => a.widths.force timing kit (by omega) edge ok cut phase lo hi,
      test,fun _ lo hi _ _ => a.widths.early edge (by omega) lo hi,?_⟩
    intro t u one good
    obtain ⟨_,_,zero⟩ := edge.first_entry (by omega) ok cut (by omega : 0+2≤b)
    apply cap h (by omega) edge phase
    exact final_hold timing kit (by omega) (by omega) edge phase ok one zero
      (a.narrow _ (Nat.mod_lt _ c.positive)) (first h (by omega)) good
  exact ⟨go pair.left px (by omega) both.1,go pair.right py (by omega) both.2⟩

theorem comparison_of_gate (a : Gate c plan A N) (prices : Price.Facts c L g)
    (stop : Run.Blocked c L (Price.marked c L g) N)
    (delays : ∃ H, ∀ h≥H, Delays c plan A L g N h)
    (sel : Selection c plan A L g N e m) : Comparison c m e :=
  ⟨plan,A,L,g,N,⟨prices,stop,a.peaks,delays⟩,a.supply sel⟩

end Classification.General.Radix

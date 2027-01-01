import Classification.General.PreSurviveTrack
import Classification.General.WideLaunch

/-!
Nonnegative continuation at any price from C to b, starting from a
large enough height at any of the first clocks. Only the two-digit
witness is needed. The same estimates control the logarithmic lag.
-/
namespace Classification.General.PreSurvive
open WideTrack

variable {b lo hi i : Nat} {C g p : Int} {U x : Nat → Int}
  {r : Obstruction.Row} {D : Requests.Data}

/-- Complete a finite exact segment without constraining its given outputs. -/
def prolong (b hi : Nat) (g : Int) (x : Nat → Int) : Nat → Int
  | 0 => x 0
  | j+1 => if j < hi then x (j+1) else
      Chart.positive b g j (prolong b hi g x j).toNat

theorem agree {j : Nat} (le : j ≤ hi) : prolong b hi g x j = x j := by
  cases j with
  | zero => rfl
  | succ j => rw [prolong,if_pos (show j < hi from le)]

theorem finite (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (price : C ≤ g) (cap : g ≤ b) (w : Good b C p U)
    (early : lo ≤ clock b) (large : (buffer b:Int) ≤ x lo)
    (norm : Chart.Normal b g ⟨lo,x lo⟩ p)
    (steps : ∀ j, lo ≤ j → j < hi → 0 ≤ x j → x (j+1) = Chart.positive b g j (x j).toNat) :
    ∀ j, lo ≤ j → j ≤ hi → Safe b j (x j) := by
  have follow : Follows b g lo (prolong b hi g x) := by
    intro j l pos
    rw [prolong]
    split
    · rename_i lt
      rw [agree (Nat.le_of_lt lt)] at pos ⊢
      exact steps j l lt pos
    rfl
  intro j l u
  have start := agree (b:=b) (g:=g) (x:=x) (Nat.le_trans l u)
  rw [← agree (b:=b) (g:=g) (x:=x) u]
  exact all hb cost price cap w early (by rwa [start]) (by rwa [start]) follow j l

theorem covered_safe (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (price : D.C ≤ g) (cap : g ≤ r.b) (allowed : Matched.Group r i p)
    (early : lo ≤ clock r.b) (large : (buffer r.b:Int) ≤ x lo)
    (norm : Chart.Normal r.b g ⟨lo,x lo⟩ p)
    (steps : ∀ j, lo ≤ j → j < hi → 0 ≤ x j → x (j+1) = Chart.positive r.b g j (x j).toNat) :
    ∀ j, lo ≤ j → j ≤ hi → Safe r.b j (x j) := by
  have ok : Physical.AllPhases r p := by
    obtain ⟨s,_,rfl⟩ := allowed
    exact ⟨s,trivial,rfl⟩
  obtain ⟨U,w⟩ := WideWitness.good tests (List.of_mem_zip mem).1 mem hb p ok
  exact finite hb (Physical.Pre.prices mem hb).1 price cap w early large norm steps

theorem covered (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (price : D.C ≤ g) (cap : g ≤ r.b) (allowed : Matched.Group r i p)
    (early : lo ≤ clock r.b) (large : (buffer r.b:Int) ≤ x lo)
    (norm : Chart.Normal r.b g ⟨lo,x lo⟩ p)
    (steps : ∀ j, lo ≤ j → j < hi → 0 ≤ x j → x (j+1) = Chart.positive r.b g j (x j).toNat) :
    ∀ j, lo ≤ j → j ≤ hi → 0 ≤ x j :=
  fun j l u => (covered_safe tests mem hb price cap allowed early large norm steps j l u).1

/-- Convert the integer dynamics to a nonnegative exact portion with
the same normalized phase, including both endpoints. -/
theorem ordinary (hb : 2 ≤ b) (norm : Chart.Normal b g ⟨lo,x lo⟩ p)
    (steps : ∀ j, lo ≤ j → j < hi → 0 ≤ x j → x (j+1) = Chart.positive b g j (x j).toNat)
    (live : ∀ j, lo ≤ j → j ≤ hi → 0 ≤ x j) :
    ExactPortion b g lo hi (fun j => (x j).toNat) ∧
    PortionPhase b g lo hi (fun j => (x j).toNat) p := by
  have seg : ExactPortion b g lo hi (fun j => (x j).toNat) := by
    intro j l u
    rw [Int.toNat_of_nonneg (live _ (by omega) u)]
    exact steps j l u (live j l (Nat.le_of_lt u))
  refine ⟨seg,?_⟩
  intro j l u
  have root := live lo (Nat.le_refl _) (Nat.le_trans l u)
  exact seg.phase hb (by rwa [Int.toNat_of_nonneg root]) j l u

end Classification.General.PreSurvive

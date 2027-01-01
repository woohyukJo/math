import Classification.General.PreNearbyMeet

/-!
Two local assertions suffice at any single fixed clock. The radius
and meeting time can be chosen after the required exceptional density,
but the onset constant of the successful launches must be fixed first.
-/
namespace Classification.General.PreNearby
open HeightRows PreUnitLift

def MeetLaw (b : Nat) (A : Int) (s : Nat) :=
  ∀ K k : Nat, 0 < k → ∃ H M, SparseAt b k M fun v =>
    ¬ ∀ w, Near b K v w → Meet b A s H v w

def Net (b : Nat) (a p : Int) (m s C : Nat) :=
  ∀ k : Nat, 0 < k → ∃ K M, SparseAt b k M fun v =>
    ¬ (Chart.Normal b (a+m) ⟨s,v⟩ p →
      ∃ w, Near b K v w ∧ AtClock b a p m s C w)

variable {b m s C : Nat} {a p : Int}

theorem of_net (hb : 2 ≤ b) (hm : m < b)
    (law : MeetLaw b (a+m) s) (images : Net b a p m s C) : TypicalAt b a p m s := by
  refine ⟨2*C+2,?_⟩
  intro k pos
  obtain ⟨K,M,near⟩ := images (3*k) (by omega)
  obtain ⟨H,J,meet⟩ := law K (3*k) (by omega)
  obtain ⟨V,pass⟩ := transfer hb hm K H a p s C
  obtain ⟨D,small⟩ := bounded b V (3*k) (by omega)
  refine ⟨M+J+D,?_⟩
  intro A T n top long
  rw [Nat.add_mul,Nat.add_mul] at long
  obtain ⟨ys,ly,cy⟩ := near A T n top (by omega)
  obtain ⟨zs,lz,cz⟩ := meet A T n top (by omega)
  obtain ⟨xs,lx,cx⟩ := small A T n top (by omega)
  rw [Nat.mul_assoc] at ly lz lx
  refine ⟨xs++ys++zs,by rw [List.length_append,List.length_append,Nat.mul_add,Nat.mul_add]; omega,?_⟩
  intro v l u fail
  by_cases tiny : v < V
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (cx v l u tiny))))
  by_cases collide : ∀ w, Near b K v w → Meet b (a+m) s H v w
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    apply cy v l u
    intro net
    apply fail
    intro label
    obtain ⟨w,dist,success⟩ := net label
    exact pass v (by omega) w dist (collide w dist) success label
  exact List.mem_append.mpr (.inr (cz v l u collide))

theorem tagged (hb : 2 ≤ b) (hm : m < b)
    (law : MeetLaw b (a+m) s) (images : Net b a p m s C) :
    ∃ U, Negligible b fun v => ¬ Tagged b a p m U v :=
  (of_net hb hm law images).tagged hb hm

end Classification.General.PreNearby

import Classification.General.FinalBlock
import Classification.General.EntranceCriterion

/-!
Three of the four entrance implications now follow from the comparison
data. The only placement-specific obligation is to label a last hold
inside the obstruction window when the next arrival is rejected.
Both choices of height use exactly this obligation.
-/

namespace Classification.General.Physical

open FiniteEntrance SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {b e d0 h Y x y k N T W m α : Nat}

def HoldTest (F : Data r D) (e h Y x k N : Nat) : Prop :=
  ∀ j s i, 2 ≤ j → j ≤ r.J → ¬ Entry F e h Y x k N (j-1) →
    LastMarked (BlockMark r.b e h Y x D.C) j s →
    GroupAt r e h Y x k D.C j s i → AfterCut r D e h Y x j s →
    OnTime r D e h Y x j s i → F.bad j i

def PairTest (F : Data r D) (e x y k N h Y : Nat) : Prop :=
  HoldTest F e h Y x k N ∧ HoldTest F e h Y y k N

def PlacementTests (F : Data r D) (e m : Nat) : Prop :=
  OnProgression r D.C e (PairTest F e) ∨ OnShifts r D.C e m (PairTest F e)

theorem HoldTest.exits (test : HoldTest F e h Y x k N)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (facts : Uniform F N T W h) (ready : LaunchAt F h)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (cut : entryCutoff r.b d0 x D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) :
    Exits F e h Y x k N := by
  obtain ⟨_,_,_,plan,large⟩ := ready.common
  exact ⟨exits_reach hr plan large ready.feed edge hx cut facts.reverse facts.width phase,
    test,exits_left hr ready.large edge (fun j hj => ready.widths j (by omega)),
    exits_finalBlock hr covered facts ready edge hx cut phase⟩

/-- Enlarging the height cutoff first yields the same data on both
paths, for either kind of admissible placement. -/
theorem PairTest.together (test : PairTest F e x y k N h Y)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (facts : Uniform F N T W h) (ready : LaunchAt F h)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (pair : RowPair r e x y)
    (cut : entryCutoff r.b d0 x D.C + entryCutoff r.b d0 y D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) :
    Together F e x y k N h Y := by
  have py : (2^k*r.x+(y+e))%(r.b-1) = 0 := by
    rw [← Nat.add_mod_mod, ← pair.equal, Nat.add_mod_mod, phase]
  exact ⟨test.1.exits hr covered facts ready edge pair.left (by omega) phase,
    test.2.exits hr covered facts ready edge pair.right (by omega) py⟩

theorem PlacementTests.exits (tests : PlacementTests F e m)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (P : Prices F) (boot : Launches F) : Direct F e ∨ Shifted F e m := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨n,T,W,prices⟩ := P.uniform hr covered
  obtain ⟨l,launch⟩ := boot.eventual hr covered
  rcases tests with direct | ⟨A,U,V,K,large,cell,shift⟩
  · left
    intro x y pair k hk phase n₀
    obtain ⟨N,size,u,h₀,hu,good⟩ := direct x y pair k hk phase (n+n₀)
    obtain ⟨f,facts⟩ := prices N (by omega)
    refine ⟨N,by omega,u,h₀,hu,?_⟩
    intro d after
    obtain ⟨g,test⟩ := good d after
    refine ⟨l+f+g+entryCutoff r.b d x D.C+entryCutoff r.b d y D.C,?_⟩
    intro h Y hh eq edge
    exact (test h Y (by omega) eq edge).together hr covered (facts h (by omega))
      (launch h (by omega)) edge pair (by omega) phase
  right
  refine ⟨A,U,V,K,large,cell,?_⟩
  intro x y pair k hk phase n₀
  obtain ⟨N,size,ctrl⟩ := shift x y pair k hk phase (n+n₀)
  obtain ⟨f,facts⟩ := prices N (by omega)
  refine ⟨N,by omega,ctrl.lift (by omega) (by omega) ?_⟩
  intro d _
  refine ⟨l+f+entryCutoff r.b d x D.C+entryCutoff r.b d y D.C,?_⟩
  intro h Y hh edge test
  exact test.together hr covered (facts h (by omega)) (launch h (by omega))
    edge pair (by omega) phase

theorem PlacementTests.success (tests : PlacementTests F e m)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (P : Prices F) (boot : Launches F)
    (factor : r.b-1 = 2^α*m) (odd : m%2=1) : RowSuccess r e :=
  P.success hr covered factor odd (tests.exits hr covered P boot)

/-- Supplying the actual prices, launches and one hold test on each
row gives the full classification on the checked interval. -/
def ReducedInputs (b m e : Nat) : Prop :=
  ∀ r ∈ Obstruction.rows, r.b = b →
    ∃ D ∈ Requests.estimates, D.b = r.b ∧ D.x = r.x ∧
      ∃ F : Data r D, Prices F ∧ Launches F ∧ PlacementTests F e m

theorem ReducedInputs.inputs (src : ReducedInputs b m e) : Inputs b m e := by
  intro r hr hrb
  obtain ⟨D,hd,base,key,F,P,boot,tests⟩ := src r hr hrb
  exact ⟨D,hd,base,key,F,P,tests.exits hr (Requests.estimate_covered hr hd base key) P boot⟩

theorem ReducedInputs.meet_iff (src : ReducedInputs b m e) (hb : 11 ≤ b)
    (upper : b ≤ 256) (factor : b-1 = 2^α*m) (odd : m%2=1)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  src.inputs.meet_iff hb upper factor odd hx hy

end Classification.General.Physical

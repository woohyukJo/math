import Classification.General.PreThreshold

/-!
The largest admissible unit price only enlarges the right entrance.
This monotonicity holds for the same heights and both allowed
methods of selecting them.
-/
namespace Classification.General.Physical.Pre

open SiteTiming FiniteEntrance

abbrev PathTest := Nat → Nat → Nat → Nat → Nat → Prop

def pair (test : PathTest) (x y k N h Y : Nat) :=
  test x k N h Y ∧ test y k N h Y

def Places (r : Obstruction.Row) (D : Requests.Data) (e m : Nat) (test : PathTest) : Prop :=
  OnProgression r D.C e (pair test) ∨ OnShifts r D.C e m (pair test)

variable {r : Obstruction.Row} {D : Requests.Data} {e m x y k N h Y j : Nat}
    {test target : PathTest} {u v : Nat → Int} {tag : Nat → Option Nat}

def Transfer (r : Obstruction.Row) (D : Requests.Data) (e : Nat)
    (test target : PathTest) : Prop :=
  ∃ n, ∀ N ≥ n, ∀ x k d, Permitted e x → (2^k*r.x+(x+e))%(r.b-1) = 0 → e < d →
    ∃ B, ∀ h Y, B < h → BridgeBoundary r.b e d h Y D.C →
      test x k N h Y → target x k N h Y

theorem Places.transfer (src : Places r D e m test) (hb : 2 ≤ r.b)
    (step : Transfer r D e test target) : Places r D e m target := by
  obtain ⟨n,one⟩ := step
  have both (x y k N : Nat) (paths : RowPair r e x y)
      (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) (large : n ≤ N) (d : Nat) (hd : e < d) :
      ∃ B, ∀ h Y, B < h → BridgeBoundary r.b e d h Y D.C →
        pair test x y k N h Y → pair target x y k N h Y := by
    have other : (2^k*r.x+(y+e))%(r.b-1) = 0 := by
      rw [← Nat.add_mod_mod, ← paths.equal, Nat.add_mod_mod, phase]
    obtain ⟨L,left⟩ := one N large _ _ d paths.left phase hd
    obtain ⟨R,right⟩ := one N large _ _ d paths.right other hd
    exact ⟨L+R,fun h Y hh edge ok =>
      ⟨left h Y (by omega) edge ok.1, right h Y (by omega) edge ok.2⟩⟩
  rcases src with direct | ⟨A,T,W,K,large,cell,shift⟩
  · left
    intro x y paths k hk phase n₀
    obtain ⟨N,size,u,h₀,hu,good⟩ := direct x y paths k hk phase (n+n₀)
    refine ⟨N,by omega,u,h₀,hu,?_⟩
    intro d hd
    obtain ⟨g,valid⟩ := good d hd
    obtain ⟨B,move⟩ := both x y k N paths phase (by omega) d hd
    exact ⟨B+g,fun h Y hh eq edge => move h Y (by omega) edge (valid h Y (by omega) eq edge)⟩
  right
  refine ⟨A,T,W,K,large,cell,?_⟩
  intro x y paths k hk phase n₀
  obtain ⟨N,size,ctrl⟩ := shift x y paths k hk phase (n+n₀)
  exact ⟨N,by omega,ctrl.lift hb (by omega) (both x y k N paths phase (by omega))⟩

theorem wider (hr : r ∈ Obstruction.rows) (le : ∀ i < r.groups, u i ≤ v i)
    (ok : Entry (choice r D u tag) e h Y x k N j) :
    Entry (choice r D v tag) e h Y x k N j := by
  obtain ⟨t,lo,hi,first,s,w,enter,eq,side⟩ := ok
  refine ⟨t,lo,hi,first,s,w,enter,eq,?_⟩
  rcases side with small|large
  · exact .inl small
  right
  let g := arrival r k s
  have hg : g < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have ord : launch r D j g (u g) ≤ launch r D j g (v g) := by
    have := le g hg
    unfold launch
    omega
  change r.b^h ≤ w+1+(launch r D j g (u g)*r.b^(h-1)+N*h) at large
  exact Nat.le_trans large
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ ord) _) _)

abbrev hold (F : Data r D) (e : Nat) : PathTest :=
  fun x k N h Y => HoldTest F e h Y x k N

theorem raise_unit (hr : r ∈ Obstruction.rows) (le : ∀ i < r.groups, u i ≤ v i)
    (src : PlacementTests (choice r D u tag) e m) :
    PlacementTests (choice r D v tag) e m := by
  have hb := (Obstruction.row_radix hr).1
  apply Places.transfer (test := hold (choice r D u tag) e)
    (target := hold (choice r D v tag) e) (r := r) (D := D) (e := e) (m := m) src (by omega)
  refine ⟨0,?_⟩
  intro N _ x k d _ _ _
  refine ⟨0,?_⟩
  intro h Y _ _ old j s i low high miss
  exact old j s i low high (fun found => miss (wider hr le found))

theorem price_free (mem : (r,D) ∈ Requests.records) (peaks : PeakBatch.Peaks r D) :
    Remaining r D e m ↔
      ∃ tag, Failures r tag ∧ PlacementTests (choice r D (unitAt r D) tag) e m := by
  constructor
  · rintro ⟨u,labels,U,F,tests⟩
    exact ⟨labels,F,raise_unit (List.of_mem_zip mem).1
      (fun _ hi => unit_max (Requests.record_covered mem) hi U) tests⟩
  rintro ⟨labels,F,tests⟩
  exact ⟨unitAt r D,labels,canonical mem peaks,F,tests⟩

end Classification.General.Physical.Pre

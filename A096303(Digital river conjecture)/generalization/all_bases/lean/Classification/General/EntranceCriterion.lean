import Classification.General.PhysicalEntrance

/-! One conditional classification theorem for the two sources of
entrance data. Both routes use the same actual signed coordinates and
the same timing and late-entry theorems. -/
namespace Classification.General

open HeightRows

/-- The usable outer heights can be required to exceed any fixed
threshold prescribed after d is known. -/
theorem ShiftControl.lift {b e K : Nat} {C : Int} {goal goal' : Nat → Nat → Prop}
    (control : ShiftControl b e K C goal) (hb : 2 ≤ b) (hK : 0 < K)
    (improve : ∀ d, e < d → ∃ R, ∀ h Y, R < h → BridgeBoundary b e d h Y C →
      goal h Y → goal' h Y) : ShiftControl b e K C goal' := by
  obtain ⟨l,u,q,j,a,hl,left,right,slope,source⟩ := control
  refine ⟨l,u,q,j,a,hl,left,right,slope,?_⟩
  intro d after pad
  obtain ⟨R,step⟩ := improve d after
  obtain ⟨F,Bad,N,c,N₀,E,thin,cofinal⟩ := source d after pad
  refine ⟨F,Bad,N,c,N₀+K+(b-1)*R,E,thin,?_⟩
  intro H
  obtain ⟨h,order,input⟩ := cofinal H
  refine ⟨h,order,?_⟩
  intro t n X Z ht ht' hn low high ha first error eq
  obtain ⟨moves,count,size,applyAt⟩ :=
    input t n X Z ht ht' (by omega) low high ha first error eq
  refine ⟨moves,count,size,?_⟩
  intro r mem safe Y boundary
  have hp := pow_grows hb n
  have rows : 1 ≤ b^n/K := by rw [Nat.le_div_iff_mul_le hK,Nat.one_mul]; omega
  have lo := ((mem_interval (by omega : 0 < b-1)).mp mem).1
  have := Nat.le_mul_of_pos_left (b^n) (by omega : 0 < 2*(b^n/K))
  have large : R < r := Nat.lt_of_mul_lt_mul_left
    (by omega : (b-1)*R < (b-1)*r)
  exact step r Y large boundary (applyAt r mem safe Y boundary)

namespace Physical

open FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {b m α e h Y x y k N : Nat}

def Together (F : Data r D) (e x y k N h Y : Nat) : Prop :=
  Exits F e h Y x k N ∧ Exits F e h Y y k N

/-- The progression can be chosen separately for each pair. Both
paths then face the same placements. -/
def OnProgression (r : Obstruction.Row) (C : Int) (e : Nat)
    (goal : Nat → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ x y, RowPair r e x y → ∀ k < r.ell,
    (2^k*r.x+(x+e))%(r.b-1) = 0 → ∀ N₀, ∃ N ≥ N₀, ∃ u h₀, 0 < u ∧
      ∀ d, e < d → ∃ H, ∀ h Y, H < h → h%u = h₀%u →
        BridgeBoundary r.b e d h Y C → goal x y k N h Y

/-- The second route specifies the finite array of shifted exceptional
sets before selecting a common height from the local fast passage. -/
def OnShifts (r : Obstruction.Row) (C : Int) (e m : Nat)
    (goal : Nat → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∃ (A : Int) (T W K : Nat), 6*r.b ≤ K ∧ LocalExitLaw r.b m T W K A ∧
    ∀ x y, RowPair r e x y → ∀ k < r.ell,
      (2^k*r.x+(x+e))%(r.b-1) = 0 → ∀ N₀, ∃ N ≥ N₀,
        ShiftControl r.b e K C (goal x y k N)

def Direct (F : Data r D) (e : Nat) := OnProgression r D.C e (Together F e)

def Shifted (F : Data r D) (e m : Nat) := OnShifts r D.C e m (Together F e)

theorem Together.paths {T W d0 : Nat} (out : Together F e x y k N h Y)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (P : Prices F) (facts : Uniform F N T W h)
    (edge : BridgeBoundary r.b e d0 h Y D.C)
    (pair : RowPair r e x y)
    (cut : entryCutoff r.b d0 x D.C + entryCutoff r.b d0 y D.C < h)
    (px : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (py : (2^k*r.x+(y+e))%(r.b-1) = 0) :
    PhysicalPath r e (r.b^h) Y x T W ∧ PhysicalPath r e (r.b^h) Y y T W :=
  ⟨out.1.path hr covered P facts edge pair.left (by omega) px,
   out.2.path hr covered P facts edge pair.right (by omega) py⟩

theorem Prices.success (P : Prices F) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D)
    (hD : r.b-1 = 2^α*m) (hm : m%2 = 1) (exits : Direct F e ∨ Shifted F e m) :
    RowSuccess r e := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨N₀,T,W,provide⟩ := P.uniform hr covered
  rcases exits with direct | ⟨A,U,V,K,hK,localExit,shifted⟩
  · apply RowSuccess.of_progression (by omega) hD hm
    intro x y pair
    obtain ⟨k,hk,px,py⟩ := pair.both
    obtain ⟨N,large,u,h₀,hu,run⟩ := direct x y pair k hk px N₀
    obtain ⟨H,steps⟩ := provide N large
    refine ⟨D.C,T,W,u,h₀,hu,?_⟩
    intro d after
    obtain ⟨H₀,late⟩ := run d after
    refine ⟨H+H₀+entryCutoff r.b d x D.C+entryCutoff r.b d y D.C,?_⟩
    intro h Y hh eq _ edge
    exact (late h Y (by omega) eq edge).paths hr covered P (steps h (by omega))
      edge pair (by omega) px py
  · apply RowSuccess.of_shifts hr (by omega) hD hm hK localExit
    intro x y pair
    obtain ⟨k,hk,px,py⟩ := pair.both
    obtain ⟨N,large,control⟩ := shifted x y pair k hk px N₀
    obtain ⟨H,steps⟩ := provide N large
    refine ⟨D.C,T,W,control.lift (by omega) (by omega) ?_⟩
    intro d _
    refine ⟨H+entryCutoff r.b d x D.C+entryCutoff r.b d y D.C,?_⟩
    intro h Y hh edge out
    exact out.paths hr covered P (steps h (by omega)) edge pair (by omega) px py

/-- The two residual kinds of input for a row are a set of comparison
bounds and local entrance estimates at suitable placements. All row
and timing checks are supplied by the imported kernel theorems. -/
def Inputs (b m e : Nat) : Prop :=
  ∀ r ∈ Obstruction.rows, r.b = b →
    ∃ D ∈ Requests.estimates, D.b = r.b ∧ D.x = r.x ∧
      ∃ F : Data r D, Prices F ∧ (Direct F e ∨ Shifted F e m)

theorem Inputs.rows (src : Inputs b m e) (factor : b-1 = 2^α*m) (odd : m%2=1) :
    ∀ r ∈ Obstruction.rows, r.b = b → RowSuccess r e := by
  intro r hr hrb
  obtain ⟨D,hd,base,key,F,prices,paths⟩ := src r hr hrb
  exact prices.success hr (Requests.estimate_covered hr hd base key)
    (hrb.symm ▸ factor : r.b-1=2^α*m) odd paths

theorem Inputs.classify (src : Inputs b m e) (hb : 11 ≤ b) (upper : b ≤ 256)
    (factor : b-1 = 2^α*m) (odd : m%2=1) : ExactCycles b m e :=
  finite_exact_cycles hb upper factor (src.rows factor odd)

theorem Inputs.meet_iff (src : Inputs b m e) (hb : 11 ≤ b) (upper : b ≤ 256)
    (factor : b-1 = 2^α*m) (odd : m%2=1) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  finite_meet_iff hb upper factor odd (src.rows factor odd) x y hx hy

end Physical
end Classification.General

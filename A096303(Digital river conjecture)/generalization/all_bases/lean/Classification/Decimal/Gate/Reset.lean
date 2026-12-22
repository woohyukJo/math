import Classification.Decimal.Gate.Fresh
namespace Classification.Decimal.GateBound
open Clock

variable {h d u i j r n v : Nat} {w : Int}

/-- Keep the repeat count fixed while traversing the rest of the block. -/
theorem finishRows (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤i) (small : Fresh h d i w) (start : i≤j) (time : j<10^h) :
    ∃ z, Run D h (2+d) u j r z ∧ Fresh h d j z ∧
      trial D h (2+d) j z<((10^h:Nat):Int) := by
  induction j with
  | zero =>
    have g := freshStep s p lo (by omega) small
    rw [show i=0 by omega] at g p small
    exact ⟨w,p,small,g.1⟩
  | succ j ih =>
    by_cases eq : i=j+1
    · have g := freshStep s p lo (by omega) small
      rw [eq] at g p small
      exact ⟨w,p,small,g.1⟩
    obtain ⟨z,t,v,_⟩ := ih (by omega) (by omega)
    obtain ⟨_,m,b⟩ := freshStep s t (by omega) (by omega) v
    exact ⟨_,m,b,(freshStep s m (by omega) time b).1⟩

theorem lateResult (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤i) (hi : i<10^h) (small : Fresh h d i w)
    (hit : Passes D h (2+d) u n v) : Near h (10^(h/2)) v := by
  have pos : 0<10^h := D.pow_pos _
  have t : 10^h-1<10^h := by omega
  obtain ⟨z,path,b,no⟩ := finishRows s p lo small (by omega : i≤10^h-1) t
  rw [identify D s.setup (by omega : 10^h-1+1=10^h) path no hit]
  unfold Near output
  split
  next neg =>
    have := s.negative _ _ _ _ _ s.setup t path
    left;omega
  next ge =>
    have e := freshCap s t b (by omega)
    have cap := (size h s.height).2.2.2.2
    have co : 2+d≤5 := by have := s.stage;omega
    have : D.s z.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
    right
    change 10^h≤(((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat+10^(h/2)
    omega

/-- A repeat on row i. No condition on earlier repeats is imposed. -/
def RepeatAt (h c u i : Nat) := ∃ r w, Run D h c u i r w ∧
  (10^h:Nat)≤trial D h c i w

theorem reset (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (hi : i<10^h) :
    ∃ r x, x≤9*h+5 ∧ Run D h (2+d) u i (r+1) (x:Nat) := by
  obtain ⟨r,w,t,big⟩ := p
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init t hi).1
  have g := repeatSmall D (fits D s.setup) ok big
  let z : Int := trial D h (2+d) i w-(10^h:Nat)
  have hz : 0≤z := g.2.1
  have ub : z<((9*h+(2+d):Nat):Int) := g.2.2.1
  have := s.stage
  refine ⟨r,z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hz]
  exact .repeatRow t ok big

theorem lateRepeat (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (lo : late h d≤i) (hi : i<10^h) (hit : Passes D h (2+d) u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨r,x,ub,t⟩ := reset s p hi
  exact lateResult s t lo hi (freshStart s t lo (by omega)) hit

end Classification.Decimal.GateBound

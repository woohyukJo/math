import Classification.OctalFresh
namespace Classification.Octal.GateBound
open Clock

variable {h a d u i j r n v : Nat} {w : Int}

/-- Keep the repeat count fixed while traversing the rest of the block. -/
theorem finishRows (s : Scene h a d u) (p : Run O h (a+d) u i r w)
    (lo : late h d≤i) (small : Fresh h a d i w) (start : i≤j) (time : j<8^h) :
    ∃ z, Run O h (a+d) u j r z ∧ Fresh h a d j z ∧
      trial O h (a+d) j z<((8^h:Nat):Int) := by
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

theorem lateResult (s : Scene h a d u) (p : Run O h (a+d) u i r w)
    (lo : late h d≤i) (hi : i<8^h) (small : Fresh h a d i w)
    (hit : Passes O h (a+d) u n v) : Near h (8^(h/2)) v := by
  have pos : 0<8^h := O.pow_pos _
  have t : 8^h-1<8^h := by omega
  obtain ⟨z,path,b,no⟩ := finishRows s p lo small (by omega : i≤8^h-1) t
  rw [identify O s.setup (by omega : 8^h-1+1=8^h) path no hit]
  unfold Near output
  split
  next neg =>
    have := s.negative _ _ _ _ _ s.setup t path
    left;omega
  next ge =>
    have e := freshCap s t b (by omega)
    have cap := (size h s.height).2.2.2.2
    have co : a+d≤5 := by have := s.cycle;have := s.stage;omega
    have : O.s z.toNat≤7*h := O.lowDigits h _ (by change _<8^h;omega)
    right
    change 8^h≤(((8^h:Nat):Int)-1-z-O.s z.toNat-(a+d:Nat)+(7*h:Nat)).toNat+8^(h/2)
    omega

/-- A repeat on row i. No condition on earlier repeats is imposed. -/
def RepeatAt (h c u i : Nat) := ∃ r w, Run O h c u i r w ∧
  (8^h:Nat)≤trial O h c i w

theorem reset (s : Scene h a d u) (p : RepeatAt h (a+d) u i)
    (hi : i<8^h) :
    ∃ r x, x≤7*h+5 ∧ Run O h (a+d) u i (r+1) (x:Nat) := by
  obtain ⟨r,w,t,big⟩ := p
  have ok := (safe O s.setup.large (fits O s.setup) s.setup.init t hi).1
  have g := repeatSmall O (fits O s.setup) ok big
  let z : Int := trial O h (a+d) i w-(8^h:Nat)
  have hz : 0≤z := g.2.1
  have ub : z<((7*h+(a+d):Nat):Int) := g.2.2.1
  have := s.cycle
  have := s.stage
  refine ⟨r,z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hz]
  exact .repeatRow t ok big

theorem lateRepeat (s : Scene h a d u) (p : RepeatAt h (a+d) u i)
    (lo : late h d≤i) (hi : i<8^h) (hit : Passes O h (a+d) u n v) :
    Near h (8^(h/2)) v := by
  obtain ⟨r,x,ub,t⟩ := reset s p hi
  exact lateResult s t lo hi (freshStart s t lo (by omega)) hit

end Classification.Octal.GateBound

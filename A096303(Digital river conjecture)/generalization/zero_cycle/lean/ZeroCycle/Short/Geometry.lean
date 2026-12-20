import ZeroCycle.Short.Neutral
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih _

def Reaches (d x v : Nat) := ∃ i, iter (R.T d) i x=v

theorem reachRefl (d x : Nat) : R.Reaches d x x := ⟨0,rfl⟩
theorem reachStep (d x : Nat) : R.Reaches d x (R.T d x) := ⟨1,rfl⟩

theorem reachTrans {d x y z : Nat} (a : R.Reaches d x y) (g : R.Reaches d y z) :
    R.Reaches d x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,l⟩ := g
  exact ⟨i+j,by rw [iter_add,e,l]⟩

theorem entry {d N B x : Nat} (hp : 0<d ∨ 0<x) (hx : x≤N)
    (hb : ∀ i<N, R.s i + d ≤ B+1) : ∃ y≤B, R.Reaches d x (N+y) := by
  by_cases h : x=N
  · subst x;exact ⟨0,Nat.zero_le _,R.reachRefl _ _⟩
  have step : x<R.T d x := by
    unfold T F
    rcases hp with h'|h'
    · omega
    have := R.s_pos x h'
    omega
  by_cases hs : R.T d x≤N
  · obtain ⟨y,l,e⟩ := entry (x:=R.T d x) (by omega) hs hb
    exact ⟨y,l,R.reachTrans (R.reachStep _ _) e⟩
  have := hb x (by omega)
  refine ⟨R.T d x-N,?_,?_⟩
  · unfold T F at *;omega
  rw [Nat.add_sub_of_le (by omega : N≤R.T d x)]
  exact R.reachStep _ _
termination_by N-x
decreasing_by omega

def drift (h : Nat) := b^h-D*h-2

def row (h p q : Nat) (y : Int) :=
  ((((p*b^h+q)*b^h:Nat):Int)+y).toNat

def mirror (h : Nat) (v : Int) := ((b^h:Nat):Int)-1-v

theorem shiftRow (h p q : Nat) (y : Int) :
    R.row h p q ((b^h:Nat)+y) = R.row h p (q+1) y := by
  unfold row
  rw [← Nat.add_assoc,Nat.succ_mul]
  omega

theorem shiftBlock (h p : Nat) (y : Int) :
    R.row h p (b^h) y = R.row h (p+1) 0 y := by
  unfold row
  rw [Nat.succ_mul,Nat.add_zero]

theorem rowPositive {h p q : Nat} {a : Int} (hh : D*h+2 ≤ b^h) (hp : (R.s p:Int)+a=2)
    (hq : q<b^h) {y : Int} (hl : 0≤y) (hu : y<(b^h:Nat)) :
    R.T (R.drift h) (R.row h p q y) =
      R.row h p (q+1) ((R.F y.toNat:Int)+R.s q-(D*h:Nat)-a) := by
  unfold T row F drift
  rw [show (((p*b^h+q)*b^h:Nat)+y).toNat=(p*b^h+q)*b^h+y.toNat by omega,
    R.prefixSum _ h _ (by omega),R.prefixSum _ h q hq,
    ← Nat.add_assoc (p*b^h) q 1,Nat.succ_mul (p*b^h+q)]
  omega

theorem rowMirror {h p q : Nat} {a : Int} (hh : D*h+2 ≤ b^h) (hp : (R.s p:Int)+a=2)
    (hq : q<b^h) {v : Int} (hl : 0≤v) (hu : v<(b^h:Nat)) :
    R.T (R.drift h) (R.row h p q (R.mirror h v)) =
      R.row h p (q+1) (R.mirror h ((R.F v.toNat:Int)+a-R.s q)) := by
  rw [R.rowPositive hh hp hq (by unfold mirror;omega) (by unfold mirror;omega)]
  have c := R.complement h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((b^h:Nat):Int)-1-v).toNat=b^h-1-v.toNat by omega]
  omega

theorem negRow {h p q : Nat} {a : Int} (hh : D*h+2 ≤ b^h) (hp : (R.s p:Int)+a=2)
    (hq : q<b^h) {y : Int} (hl : -(b^h:Nat)≤y) (hu : y<0) :
    R.T (R.drift h) (R.row h p (q+1) y) =
      R.row h p (q+1+1) (-1-((R.F (-1-y).toNat:Int)+a-R.s q)) := by
  rw [← R.shiftRow,← R.shiftRow h p (q+1)]
  rw [show ((b^h:Nat):Int)+y=R.mirror h (-1-y) by unfold mirror;omega,
    R.rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror;congr 1;omega

theorem neutralPrefix : (R.s D:Int)+(2-(D:Int))=2 := by rw [R.small D (by rw [R.base];omega)];omega
theorem activePrefix : (R.s b:Int)+1=2 := by
  have t : R.s b=1 := by simpa using R.powSum 1
  omega
theorem finalPrefix : (R.s (b+1):Int)+(0:Int)=2 := by
  have t := R.digit 1 1 R.nontriv
  rw [Nat.mul_one,R.small 1 R.nontriv] at t
  omega

/-- The local zero class is x ≡ 1 because drift h ≡ −1. -/
theorem driftPhase {h : Nat} (hh : D*h+2≤b^h) : R.EqD (R.drift h) (-1) := by
  obtain ⟨m,g⟩ := R.powPhase h
  exact ⟨m-h,by rw [Int.mul_sub];unfold drift;omega⟩

theorem zeroStep {d x : Nat} (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((R.T d x:Int)+d) 0 := by
  obtain ⟨m,w⟩ := e
  obtain ⟨n,r⟩ := R.sDiff x
  unfold T F
  exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

theorem zeroReach {d x y : Nat} (r : R.Reaches d x y) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((y:Int)+d) 0 := by
  obtain ⟨i,rfl⟩ := r
  induction i generalizing x with
  | zero => exact e
  | succ i ih => exact ih (R.zeroStep e)

theorem localPhase {d x : Nat} (r : R.EqD d (-1)) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD x 1 := by
  have t := e.sub r
  rwa [show (x:Int)+d-d=x by omega,show (0:Int)- -1=1 by omega] at t

theorem reachPhase {h x y : Nat} (hh : D*h+2≤b^h) (r : R.Reaches (R.drift h) x y)
    (e : R.EqD x 1) : R.EqD y 1 :=
  R.localPhase (R.driftPhase hh) (R.zeroReach r (by
    have := e.add (R.driftPhase hh);simpa using this))

theorem byPower (x h : Nat) : R.EqD (x*b^h:Nat) x := by
  obtain ⟨m,e⟩ := R.powPhase h
  have := congrArg (fun y : Int => (x:Int)*y) e
  refine ⟨(x:Int)*m,?_⟩
  dsimp only at this
  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (x:Int) D] at this
  rw [Int.natCast_mul]
  exact this

theorem rowPhase {h p q : Nat} {x : Int} (e : R.EqD (R.row h p q x) 1) :
    R.EqD x (1-(R.s p:Int)-q) := by
  have d := R.low
  have nz : 0<R.row h p q x := by
    by_cases z : R.row h p q x=0
    · have := e.small (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  obtain ⟨w,l⟩ := e
  obtain ⟨u,g⟩ := R.byPower (p*b^h+q) h
  obtain ⟨v,t⟩ := (R.byPower p h).trans (R.digitPhase p)
  unfold row at *
  exact ⟨w-u-v,by rw [Int.mul_sub,Int.mul_sub];omega⟩

theorem activePhase {h q x : Nat} (e : R.EqD (R.row h b q (R.mirror h x)) 1) :
    R.EqD x q := by
  obtain ⟨m,p⟩ := R.rowPhase e
  obtain ⟨u,t⟩ := R.powPhase h
  have := R.activePrefix
  unfold mirror at p
  exact ⟨u-m,by rw [Int.mul_sub];omega⟩

end ZeroCycle.Short.Radix

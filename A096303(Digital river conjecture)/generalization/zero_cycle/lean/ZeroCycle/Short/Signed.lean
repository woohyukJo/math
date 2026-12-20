import ZeroCycle.Short.Phase
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def k₀ := if D=5 then 5 else 6
def param (k : Nat) := D*k-1
def U (K : Nat) := b^(K/(2*D))
def W (K : Nat) := b^(K/(5*D))

/-- Transition from time i+1 to i. -/
def update (K e i : Nat) (x : Int) : Int :=
  if 0≤x then x+R.s x.toNat-R.s i
  else x+K-R.s (-1-x).toNat-R.s (i+e)

def run (K e t : Nat) : Nat → Int → Int
  | 0, x => x
  | n+1, x => run K e t n (R.update K e (t+n) x)

def Trace (K e T : Nat) (y : Nat → Int) :=
  ∀ i<T, y i=R.update K e i (y (i+1))

def Within (K : Nat) (x : Int) := -(R.W K:Int) ≤ x ∧ x ≤ R.W K
def Collapse (K e : Nat) := ∃ v, ∀ x, R.Within K x → R.EqD x ((R.U K:Int)-2) → R.run K e 0 (R.U K) x = v

theorem runSplit (K e a n m : Nat) (y : Int) :
    R.run K e a (n+m) y = R.run K e a n (R.run K e (a+n) m y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,run,ih,run,Nat.add_assoc]

theorem traceRun {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (a n : Nat) (hn : a+n≤T) : y a=R.run K e a n (y (a+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,← Nat.add_assoc,h (a+n) (by omega) |>.symm]
    exact ih (by omega)

theorem sDiff (x : Nat) : ∃ m : Int, (R.s x:Int)=x+D*m := by
  obtain ⟨m,h⟩ := (R.digitPhase x).symm
  exact ⟨m,h⟩

theorem updatePhase {K e : Nat} (hp : R.EqD ((K:Int)+1) e) (t : Nat) (x : Int) :
    R.EqD (R.update K e t x - ((t:Int)-2)) (2*(x-((t+1:Nat)-2 : Int))) := by
  obtain ⟨m,g⟩ := hp
  unfold update
  split
  · obtain ⟨a,u⟩ := R.sDiff x.toNat
    obtain ⟨r,v⟩ := R.sDiff t
    exact ⟨a-r,by rw [Int.mul_sub (D:Int) a r];omega⟩
  obtain ⟨a,u⟩ := R.sDiff (-1-x).toNat
  obtain ⟨r,v⟩ := R.sDiff (t+e)
  exact ⟨m-a-r,by rw [Int.mul_sub (D:Int) (m-a) r,Int.mul_sub (D:Int) m a];omega⟩

theorem phaseStep {K e t : Nat} {x : Int} (hp : R.EqD ((K:Int)+1) e)
    (h : R.EqD x ((t+1:Nat)-2:Int)) : R.EqD (R.update K e t x) ((t:Int)-2) := by
  obtain ⟨n,l⟩ := R.updatePhase hp t x
  obtain ⟨m,q⟩ := h
  exact ⟨n+(m+m),by rw [Int.mul_add,Int.mul_add];omega⟩

theorem alignedTrace {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (hp : R.EqD ((K:Int)+1) e) (init : R.EqD (y T) ((T:Int)-2)) (t : Nat) (ht : t+R.startup≤T) :
    R.EqD (y t) ((t:Int)-2) := by
  have aux (n i : Nat) (hi : i+n=T) : R.EqD (y i) ((i:Int)-2) := by
    induction n generalizing i with
    | zero => rwa [show i=T by omega]
    | succ n ih => rw [h i (by omega)];exact R.phaseStep hp (ih (i+1) (by omega))
  exact aux (T-t) t (by omega)

theorem k₀_bounds : 5 ≤ R.k₀ ∧ R.k₀≤6 ∧ R.k₀ ≤ D ∧ D≤4*R.k₀ := by
  have := R.low
  have := R.maxD
  unfold k₀;split <;> omega

theorem param_eq {k : Nat} (h : 0<k) : R.param k+1=D*k := by
  have := Nat.mul_pos R.dPos h
  unfold param
  omega

theorem paramPhase {k : Nat} (h : 0<k) : R.EqD ((R.param k:Int)+1) 0 :=
  ⟨k,by have := R.param_eq h;omega⟩

end ZeroCycle.Short.Radix

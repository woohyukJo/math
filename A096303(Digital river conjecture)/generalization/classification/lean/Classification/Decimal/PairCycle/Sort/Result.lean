import Classification.Decimal.PairCycle.Sort.Stable

namespace Classification.Decimal.PairCycle.Sort

def U (K : Nat) := 10^(K/18)
def W (K : Nat) := 10^(K/45)

def Sync (K e : Nat) := ∃ z, ∀ y : Int, -(W K:Int)≤y → y≤(W K:Int) →
    Phase (U K) y → finish K e (U K) y=z

def Cofinal := ∀ L, ∃ h≥L, Sync (9*h) 1

variable {h t u x : Nat} {y z : Int} {f : Nat → Nat}

theorem Stable.run (s : Scale h f) (g : Stable h f t y) (lim : u≤t) :
    ∃ v, Stable h f u v ∧ D.Reaches (10^h-9*h-2) (loc h t y) (loc h u v) ∧
      finish (9*h) 1 t y=finish (9*h) 1 u v := by
  induction t generalizing y with
  | zero =>
    rw [show u=0 by omega]
    exact ⟨y,g,D.reachRefl _ _,rfl⟩
  | succ t ih =>
    by_cases e : u=t+1
    · subst u;exact ⟨y,g,D.reachRefl _ _,rfl⟩
    obtain ⟨a,b⟩ := g.fit s
    have step := tickStep s.big (by omega : 0<t+1) g.time a b
    rw [Nat.add_sub_cancel] at step
    obtain ⟨v,hv,q,last⟩ := ih (g.step s) (by omega)
    exact ⟨v,hv,D.reachTrans ⟨1,step⟩ q,last⟩

/-- All local inputs reach the same descending clock in phase 3. -/
theorem commonClock : ∃ L, ∀ h≥L, ∀ f, Scale h f → ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ y, Stable h f (U (9*h)) y ∧ -(W (9*h):Int)≤y ∧ y≤(W (9*h):Int) ∧
      D.Reaches (10^h-9*h-2) x (loc h (U (9*h)) y) := by
  obtain ⟨L,g⟩ := sorted
  refine ⟨L,?_⟩
  intro h hh f s x hx label
  obtain ⟨w,a,b,r⟩ := g h hh f s x hx label
  have lt : U (9*h)<10^h := D.powStrict (by have := s.big;omega : 9*h/18<h)
  obtain ⟨y,t,q,_⟩ := (startStable s a b).run s (by omega : U (9*h)≤10^h-1)
  have := t.band s
  have := ample s
  have eq : W (9*h)=10^(h/5) := by rw [W,show 9*h/45=h/5 by omega]
  exact ⟨y,t,by rw [eq];omega,by rw [eq];omega,D.reachTrans r q⟩

theorem meetings (law : Cofinal) : ∀ L, ∃ h≥L, LocalMeeting h := by
  obtain ⟨T,g⟩ := commonClock
  obtain ⟨S,e⟩ := scales
  intro L
  obtain ⟨h,hh,z,test⟩ := law (L+S+T)
  obtain ⟨f,s⟩ := e h (by omega)
  have reach (x : Nat) (hx : x≤9*10^(h+h))
      (lab : (x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) :
      Stable h f 0 z ∧ D.Reaches (10^h-9*h-2) x (loc h 0 z) := by
    obtain ⟨y,a,lo,hi,p⟩ := g h (by omega) f s x hx lab
    have goal := test y lo hi a.phase
    obtain ⟨v,b,q,last⟩ := a.run s (Nat.zero_le _)
    rw [finish] at last
    rw [← goal,last]
    exact ⟨b,D.reachTrans p q⟩
  have size : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have big : 10^h≤10^(h+h) := D.pow_mono (Nat.le_add_right _ _)
  have start := (reach 4 (by omega) (by have := power h;omega)).1
  have fit := start.fit s
  exact ⟨h,by omega,loc h 0 z,(locBound s.big start.time fit.1 fit.2).2,fun x a b => (reach x a b).2⟩

theorem pair (law : Cofinal) (e : Nat) : OneLabel 10 e 9 decLabel 3 :=
  outer (meetings law) e

theorem classification (law : Cofinal) (e : Nat) : ExactCycles 10 9 e :=
  Decimal.fromThree (pair law e)

theorem criterion (law : Cofinal) {e x y : Nat} (hx : 0<x+e) (hy : 0<y+e) :
    Meet 10 e x y ↔ Nat.gcd (x+e) 9=Nat.gcd (y+e) 9 :=
  decimalOfExact (classification law e) (by unfold Permitted;omega) (by unfold Permitted;omega)

end Classification.Decimal.PairCycle.Sort

import Classification.General.RadixRoute
import Classification.General.EntranceCriterion

/-! Turn an arithmetic obstruction and two paths at common placements into a meeting. Either progression or shift selection is allowed for each pair. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

theorem Pair.initial (p : Pair c e x y) :
    ∃ k<c.len, (2^k*c.seed+(x+e))%(b-1)=0 ∧ (2^k*c.seed+(y+e))%(b-1)=0 := by
  obtain ⟨k,fit,eq⟩ := p.phase
  unfold Orbit.atIndex at eq
  have left : (2^k*c.seed+(x+e))%(b-1)=0 := by rw [Nat.add_mod,eq,Nat.mod_self]
  exact ⟨k,fit,left,by rw [Nat.add_mod,← p.equal,eq,Nat.mod_self]⟩

def Passage (c : Orbit b) (G : Nat → Nat) (L N e h Y x k : Nat) (C : Int) (T W : Nat) :=
  ∃ B miss, Route c G L N e h Y x k C B miss ∧
    (¬miss 1 → EarlyHit b e (b^h) Y T W x)

def Both (c : Orbit b) (G : Nat → Nat) (L N e x y k : Nat) (C : Int)
    (T W h Y : Nat) :=
  Passage c G L N e h Y x k C T W ∧ Passage c G L N e h Y y k C T W

theorem Passage.early (p : Passage c G L N e h Y x k C T W)
    (edge : BridgeBoundary b e d0 h Y C) (stop : Run.Blocked c L G N) :
    EarlyHit b e (b^h) Y T W x := by
  obtain ⟨_,_,route,finish⟩ := p
  exact finish (route.accepted edge stop)

def Places (b e m : Nat) (C : Int) (goal : Nat → Nat → Prop) :=
  (∃ u h₀ : Nat, 0<u ∧ ∀ d, e<d → ∃ H, ∀ h Y, H<h → h%u=h₀%u → b*b^(h+h)≤Y →
    BridgeBoundary b e d h Y C → goal h Y) ∨
  (∃ (K T W : Nat) (A : Int), 6*b≤K ∧ LocalExitLaw b m T W K A ∧ ShiftControl b e K C goal)

theorem meet_of_places (eq : b-1=2^α*m) (hm : m%2=1) (pair : Pair c e x y)
    (stop : Run.Blocked c L G N)
    (places : Places b e m C (Both c G L N e x y k C T W)) : Meet b e x y := by
  have adapt {h Y d : Nat} (edge : BridgeBoundary b e d h Y C)
      (both : Both c G L N e x y k C T W h Y) : Entry b e x y T W h Y :=
    ⟨both.1.early edge stop,both.2.early edge stop⟩
  rcases places with ⟨u,h₀,pos,go⟩|⟨K,_,_,_,large,exit,control⟩
  · apply direct (C:=C) (L:=T) (U:=W) eq hm pair pos h₀
    intro d hd
    obtain ⟨H,all⟩ := go d hd
    exact ⟨H,fun h Y ht res room edge => adapt edge (all h Y ht res room edge)⟩
  have := c.base
  exact selected (L:=T) (U:=W) (C:=C) eq hm pair large exit
    (control.lift (by omega) (by omega) (fun _ _ => ⟨0,fun _ _ _ edge => adapt edge⟩))

def Inputs (c : Orbit b) (m e : Nat) :=
  ∃ (G : Nat → Nat) (L N : Nat), Run.Blocked c L G N ∧
    ∀ x y, Pair c e x y → ∀ k<c.len,
      (2^k*c.seed+(x+e))%(b-1)=0 → (2^k*c.seed+(y+e))%(b-1)=0 →
      ∃ C T W, Places b e m C (Both c G L N e x y k C T W)

theorem Inputs.works (a : Inputs c m e) (eq : b-1=2^α*m) (hm : m%2=1) : Works c e := by
  obtain ⟨G,L,N,stop,all⟩ := a
  intro x y pair
  obtain ⟨k,small,left,right⟩ := pair.initial
  obtain ⟨_,_,_,place⟩ := all x y pair k small left right
  exact meet_of_places eq hm pair stop place

theorem from_passages (hb : 257≤b) (eq : b-1=2^α*m) (hm : m%2=1)
    (all : ∀ c : Orbit b, c.len≤m → Inputs c m e) : ExactCycles b m e :=
  classify (by omega) eq hm (fun c size => (all c size).works eq hm)

end Classification.General.Radix

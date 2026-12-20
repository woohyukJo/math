import Ternary.Initial

namespace Ternary

/-- Every permitted input at time b lands in the output range at time a. -/
def Segment (K e b a : Nat) (src dst : Int → Prop) :=
  a ≤ b ∧ ∀ y, src y → dst (run K e a (b-a) y)

theorem combine {K e c b a : Nat} {X Y Z : Int → Prop}
    (h : Segment K e c b X Y) (g : Segment K e b a Y Z) : Segment K e c a X Z := by
  refine ⟨Nat.le_trans g.1 h.1, ?_⟩
  intro y hy
  rw [show c-a = b-a + (c-b) by have := h.1; have := g.1; omega,
    splitRun, Nat.add_sub_of_le g.1]
  exact g.2 _ (h.2 y hy)

def reduced (K : Nat) (y : Int) := -((K/2 : Nat) : Int) ≤ y ∧ y ≤ K
def ready (k : Nat) (y : Int) := -(2*(k:Int)+4) ≤ y ∧ y ≤ center k + 3*k
def middle (k : Nat) (y : Int) :=
  let v := center k - 1 - y
  (0 ≤ v ∧ 8*v ≤ 7*center k) ∨ y = -1 ∨ (center k ≤ y ∧ y ≤ center k + 3*k)
def near (k : Nat) (y : Int) :=
  y = -1 ∨ (center k - 1 - ((18*k : Nat)^3 : Nat) ≤ y ∧ y ≤ center k + 3*k)
def smallerTime (k : Nat) := offset k + U (2*k-1)

structure Stages (K e k : Nat) : Prop where
  early : Segment K e (U K-W K) (5*3^k) (reduced K) (ready k)
  first : Segment K e (5*3^k) (3*3^k) (ready k) (middle k)
  second : Segment K e (3*3^k) (3^k) (middle k) (near k)
  tail : Segment K e (3^k) (smallerTime k) (near k)
    (fun y => Within (2*k-1) (y-center k))

theorem stageReduction {K e k : Nat} (hK : 2187 ≤ K) (he : e ≤ 1)
    (st : Stages K e k) : Prepared K e k := by
  have hw : W K ≤ U K := Nat.pow_le_pow_right (by decide) (by omega)
  have init : Segment K e (U K) (U K-W K) (Within K) (reduced K) := by
    refine ⟨by omega, ?_⟩
    intro y hy
    rw [show U K - (U K-W K) = W K by omega]
    exact initial K e hK he y hy
  have h := combine (combine (combine (combine init st.early) st.first) st.second) st.tail
  refine ⟨U K-smallerTime k, (Nat.add_sub_of_le h.1).symm, ?_⟩
  intro y hy
  refine ⟨_,h.2 y hy,?_⟩
  unfold smallerTime
  omega

def AllStages := ∀ r,
  Stages (2*scale (r+1)-1) 0 (scale r) ∧ Stages (2*scale (r+1)) 1 (scale r)

theorem prepare (h : AllStages) : Preparation := by
  intro r
  have := scaleLower (r+1)
  exact ⟨stageReduction (by omega) (by decide) (h r).1,
    stageReduction (by omega) (by decide) (h r).2⟩

end Ternary

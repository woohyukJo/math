import Classification.General.RadixArrival
import Classification.General.RadixFilter

/-! Widths at the actual incoming group. A missed entrance is witnessed by a first entry between the two endpoint intervals. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

structure Plan where
  floor : Nat → Int
  left : Nat → Nat → Nat
  right : Nat → Nat → Nat

variable {plan : Plan}

def incoming (c : Orbit b) (k t : Nat) := (k+t+1)%c.groups

def Plan.early (plan : Plan) (b h j i u : Nat) :=
  2*u≤2*plan.left j i*b^(h-1)+3*((b-1)*h)

def Plan.near (plan : Plan) (b h M j i u : Nat) :=
  b^h≤u+1+plan.right j i*b^(h-1)+M*h

def Outside (c : Orbit b) (plan : Plan) (A : Int) (M e h Y x k j : Nat) :=
  ∃ t u, FirstEntry b e h Y x j A t u ∧
    ¬plan.early b h j (incoming c k t) u ∧ ¬plan.near b h M j (incoming c k t) u

def Plan.deadline (plan : Plan) (c : Orbit b) (A : Int) (j i : Nat) :=
  (A+j-plan.floor (Price.next c i)).toNat

theorem Plan.small (plan : Plan) (hb : 3≤b) (near : u<(b-1)*h+h) (j i : Nat) :
    plan.early b h j i u := by
  have := Nat.mul_le_mul_right h (by omega : 2≤b-1)
  unfold early;omega

theorem Site.following (z : Site b e h Y x A j) (c : Orbit b) (k : Nat) :
    Price.next c (z.group c k)=(z.index k+2)%c.groups := by
  rw [Price.next,group,Nat.mod_add_mod]

def InTime (plan : Plan) (c : Orbit b) (k : Nat) (z : Site b e h Y x A j) :=
  z.state.clock≤plan.deadline c A j (z.group c k)*b^(h-1)+h^3

structure Ready (c : Orbit b) (plan : Plan) (A : Int) (h M : Nat) : Prop where
  height : A.natAbs+b≤h
  size : M≤h
  radix : c.len<2^h
  reverse : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) ((b-1)*h+h)
  room : (b-1)*h+h≤b^h
  late : ∀ i<c.groups, Late c i (plan.floor i) h M

theorem Ready.on_time (a : Ready c plan A h M) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) (pos : 1≤j)
    (miss : Outside c plan A M e h Y x k (j-1)) (z : Site b e h Y x A j) :
    InTime plan c k z := by
  obtain ⟨_,_,next,left,right⟩ := miss
  unfold InTime
  have bound : Late c ((z.index k+2)%c.groups) (plan.floor ((z.index k+2)%c.groups)) h M :=
    a.late _ (Nat.mod_lt _ c.positive)
  apply z.on_time edge a.height phase a.reverse a.room bound _ pos next
  · exact Nat.le_of_not_gt (fun lt => left (plan.small c.base lt _ _))
  · unfold Plan.near at right;omega
  rw [Plan.deadline,z.following];omega

theorem Site.pre_group (z : Site b e h Y x A j) (c : Orbit b) (k : Nat) :
    z.group c k=Price.next c (z.index k%c.groups) := (Nat.mod_add_mod _ _ _).symm

theorem Site.rejected (z : Site b e h Y x A j)
    (a : Ready c plan A h M) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) (timely : InTime plan c k z)
    (delay : SiteTiming.Delay b (A+j) (c.Group (z.group c k))
      (plan.right j (z.group c k)) (plan.deadline c A j (z.group c k)) h (h^3+1)) :
    z.Single ∧ ¬plan.near b h M j (incoming c k z.t) z.u := by
  obtain ⟨one,far,_⟩ := z.alone edge a.height phase delay timely
  have eq : incoming c k z.t=z.group c k := by rw [group,z.single_index one];rfl
  have := Nat.mul_le_mul_right h a.size
  have cube := Nat.pow_le_pow_right (by have := c.base;have := a.height;omega : 0<h)
    (by decide : 2≤3)
  rw [Nat.pow_two] at cube
  refine ⟨one,?_⟩
  rw [Plan.near,eq];omega

end Classification.General.Radix

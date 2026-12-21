import Classification.Cubic.Clock
namespace Classification.Octal.Cubic
open Envelope Ascend
open Grid (space time slack)

variable {X T Y U Z k i x j y V d : Nat}

def At (k i x X T d : Nat) :=
  x≤space k X+d ∧ ∀ ⦃j y⦄, Path 3 i x j y →
    j≤time k T → y≤space k X+d

structure Arrow (X T Y U Z : Nat) : Prop where
  grow : X<Y
  range : Y≤4096
  begins : T≤Z
  cut : Z<8^5
  price : budget X T Y Z
  waits : U≤Z ∨ (O.s Y+2≤O.s Z ∧ ∀ t, Z<t → t<U → O.s Y+3≤O.s t)

theorem move (data : DataOK) (hk : 80≤k) (tag : Tagged 1 3 0 i x)
    (start : At k i x X T d) (size : d≤slack k) (g : Arrow X T Y U Z) :
    At k i x Y U (8^(k-13)) := by
  have level : 64≤k := by omega
  have lim : Y≤8^5 := by have := g.range;omega
  have sx := start.1
  have pos : 0<8^(k-13) := O.pow_pos _
  have gap : space k X+slack k<space k Y := by
    have t := Nat.mul_le_mul_right (8^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 8^(k-9)<8^(k+4) := O.powStrict (by omega : k-9<k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Path 3 i x j y → j≤time k Z+slack k → y<space k Y := by
    intro j y p hi
    by_cases early : j≤time k T
    · have := start.2 p early;omega
    by_cases late : time k T≤i
    · exact exclude data level g.grow lim g.begins g.cut g.price late hi (by omega) tag p
    obtain ⟨v,b,c⟩ := Timing.cutPath p (by omega : i≤time k T) (by omega)
    exact exclude data level g.grow lim g.begins g.cut g.price (Nat.le_refl _) hi
      (Nat.le_trans (start.2 b (Nat.le_refl _)) (Nat.add_le_add_left size _)) ((fromPath b).tagged tag) c
  refine ⟨by have := start.1;omega,?_⟩
  intro j y p hi
  by_cases early : j≤time k Z+slack k
  · have := first p early;omega
  have lt : Z<U := by
    by_cases b : U≤Z
    · have : time k U≤time k Z := Nat.mul_le_mul_right _ b;omega
    omega
  have heavyClocks := g.waits.resolve_left (by omega)
  by_cases later : time k Z+slack k≤i
  · exact wait hk g.range lt heavyClocks later hi (by have := start.1;omega) tag (fromPath p)
  obtain ⟨v,b,c⟩ := Timing.cutPath p (by omega : i≤time k Z+slack k) (by omega)
  exact wait hk g.range lt heavyClocks (Nat.le_refl _) hi
    (Nat.le_of_lt (first b (Nat.le_refl _))) ((fromPath b).tagged tag) (fromPath c)

theorem slide (hk : 80≤k) (tag : Tagged 1 3 0 i x)
    (start : At k i x X T (8^(k-13))) (lim : X<4096)
    (cost : O.s V=O.s X+1) (lo : 8*V≤T) :
    At k i x (X+1) (8*(V+1)) (8^(k-13)) := by
  have edge (q : Nat) : time k (8*q)=q*8^(k+4) := by
    rw [time,Nat.mul_comm 8 q,Nat.mul_assoc,← Nat.pow_succ']
  have le : V*8^(k+4)≤time k T := by
    rw [← edge];exact Nat.mul_le_mul_right _ lo
  have sx := start.1
  have bound : space k X≤space k (X+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨by omega,?_⟩
  intro j y p hi
  rw [edge] at hi
  by_cases early : j≤time k T
  · have := start.2 p early;omega
  by_cases late : V*8^(k+4)≤i
  · exact shift hk lim cost late hi sx tag (fromPath p)
  obtain ⟨v,a,b⟩ := Timing.cutPath p (by omega : i≤V*8^(k+4)) (by omega)
  exact shift hk lim cost (Nat.le_refl _) hi (start.2 a le)
    ((fromPath a).tagged tag) (fromPath b)

end Classification.Octal.Cubic

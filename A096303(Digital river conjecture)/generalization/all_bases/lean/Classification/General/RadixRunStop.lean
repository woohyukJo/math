import Classification.General.RadixRunGreedy

/-! A common sufficient length. The finite scan and the large-modulus bound are alternatives, with the full circle as an unconditional fallback. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def Enough (c : Orbit b) (L g N : Nat) :=
  c.groups≤N ∨ cut c L g N=true ∨
    ∃ R, b-1≤2^R ∧ 60*(R*R)<b-1 ∧ threshold R≤N

def Blocked (c : Orbit b) (L : Nat) (G : Nat → Nat) (N : Nat) :=
  ∀ S, ¬ Segment c L G S N

theorem Chain.blocked (a : Chain c L G) (low : Lower c L G g) (len : Enough c L g N) :
    Blocked c L G N := by
  intro S seg
  rcases len with full|greedy|⟨R,radix,big,long⟩
  · exact Nat.not_lt.mpr full (a.no_cycle seg)
  · exact a.exclude low greedy seg
  have := a.bound seg radix big;omega

theorem Chain.automatic (a : Chain c L G) (large : b-1≤2^R) (big : 60*(R*R)<b-1) :
    Blocked c L G (min c.groups (threshold R)) := by
  intro S seg
  exact Nat.lt_irrefl _ (a.bound seg large big)

theorem Chain.circle (a : Chain c L G) : Blocked c L G c.groups := by
  intro S seg
  exact Nat.lt_irrefl _ (a.no_cycle seg)
end Run

end Classification.General.Radix

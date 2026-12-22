import Classification.Decimal.PairCycle.Sync.Seed
import Classification.Decimal.PairCycle.Sync.Tower
import Classification.Decimal.PairCycle.Sync.Gap

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick U W)

def Shape (k : Nat) := 9*k+1=10^1111 ∨ ∃ a≥10^100, k=10^a

/-- T is the pivot, e the clock correction on the negative branch. -/
structure Data (k T K e : Nat) : Prop where
  big : 1111≤k
  kind : (k=1111 ∧ T=10^k ∧ K+2=T ∧ e=0) ∨
    (Shape k ∧ T=9*10^k ∧ K+1=T+e ∧ e≤1)

def width (k : Nat) := 10^(k/40)
def start (k : Nat) := 10^(2*(k/40)+10)
def cap (k : Nat) := 2*10^(k/40+4)
def dist (T : Nat) (y : Int) := ((T:Int)-1-y).toNat

structure Ribbon (k T K e : Nat) (y : Nat → Int) : Prop where
  data : Data k T K e
  step : ∀ t, t<19*10^k → y t=tick K e (t+1) (y (t+1))
  phase : ∀ t≤19*10^k, Phase t (y t)
  low : ∀ t≤19*10^k, -((9*k+18:Nat):Int)≤y t
  high : ∀ t≤19*10^k, y t≤((T+width k:Nat):Int)
  tight : T=9*10^k → ∀ t≤19*10^k, 2*y t≤((2*T+19*k:Nat):Int)

variable {k T K e : Nat}

theorem Data.range (g : Data k T K e) :
    10^k≤T ∧ T≤9*10^k ∧ K≤T ∧ T≤K+2 ∧ e≤1 := by
  have := g.kind;omega

theorem Data.balance (g : Data k T K e) : K%9+1=e ∨ K%9+1=e+9 := by
  have := power k
  have := g.kind;omega

theorem Data.grow (g : Data k T K e) : 300*k+600<10^k :=
  Reverse.growth D _ (by have := g.big;omega)

end Classification.Decimal.PairCycle.Sync

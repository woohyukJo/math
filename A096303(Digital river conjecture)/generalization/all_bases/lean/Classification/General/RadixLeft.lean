import Classification.General.RadixSweep
import Classification.General.LeftLaunch
import Classification.General.DelayReach

/-! Left-side estimates require only the radix, the early coefficient and the widths. A left entrance forces a hold before the lower cutoff. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

open Classification.General.Launch Physical
variable {I : Nat}

def margins (b : Nat) (A : Int) (j : Nat) :=
  if j=1 then 1 else min (b-1) ((b:Int)+A+j-↑(Reverse.margin b)).toNat

structure Widths (c : Orbit b) (plan : Plan) (A : Int) (N : Nat) : Prop where
  base : 11≤b
  space : N+4≤b
  high : (Reverse.margin b : Int)≤A+↑(b-1:Nat)
  feed : ∀ j, 1≤j → j<N+2 → ∀ i<c.groups, beta (j+1)≤plan.left j i
  top : ∀ j, 2≤j → j<N+2 → ∀ i<c.groups,
    plan.left j i<b ∧ (Reverse.margin b : Int)≤A+j+↑(b-plan.left j i:Nat)

theorem Widths.of_max (hb : 11≤b) (space : N+4≤b)
    (high : (Reverse.margin b : Int)≤A+↑(b-1:Nat))
    (eq : ∀ j i, plan.left j i=margins b A j) : Widths c plan A N := by
  refine ⟨hb,space,high,?_,?_⟩
  · intro j l r i _
    rw [eq,margins,beta]
    split <;> split <;> omega
  intro j l r i _
  rw [eq,margins,if_neg (by omega)]
  omega

/-- Adapter to a lemma which reads only C. No numerical requests are used. -/
def atPrice (b : Nat) (A : Int) : Requests.Data := ⟨b,0,A,none,[],[],[],[],0⟩

theorem Widths.early (a : Widths c plan A N)
    (edge : BridgeBoundary b e d0 h Y A) (hh : 24≤h)
    (hj : 2≤j) (top : j<N+2) (entry : FirstEntry b e h Y x j A t u)
    (small : plan.early b h j (incoming c k t) u) :
    ∃ s, BlockMark b e h Y x A j s ∧ ¬Beyond b e h Y x A j s := by
  have bound : incoming c k t<c.groups := Nat.mod_lt _ c.positive
  obtain ⟨cap,margin⟩ := a.top j hj top _ bound
  have wide := a.feed j (by omega) top _ bound
  rw [beta,if_neg (by omega)] at wide
  have := a.space
  obtain ⟨l,_,_,_,hit,stop⟩ :=
    left_mark_early (r:=c.asRow) (D:=atPrice b A) a.base hh edge hj
      (show j<b by omega) entry (by omega : 1≤plan.left j (incoming c k t)) cap margin small
  exact ⟨t+1+l,hit,stop⟩

end Classification.General.Radix

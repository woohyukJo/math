import Classification.Decimal.PairCycle.Sort.Result

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

def size (K : Nat) := 10^(K/36)

variable {K e i : Nat} {y : Int}

private theorem room (big : 9998≤K) : K+1≤W K ∧ W K<size K ∧ size K<U K := by
  have grow : 300*(K/45)+600<10^(K/45) := Reverse.growth D _ (by omega)
  exact ⟨by unfold W;omega,D.powStrict (by omega : K/45<K/36),
    D.powStrict (by omega : K/36<K/18)⟩

/-- Either the corresponding side of the target interval holds, or
    the initial distance from that side has decreased by at least i. -/
private def Band (K i : Nat) (y : Int) :=
  (-(K:Int)≤2*y ∨ (i:Int)-(W K:Int)≤y) ∧
  (y≤(K:Int)+1 ∨ y+i≤(W K:Int))

private theorem bandStep (big : 9998≤K) (small : e≤1)
    (hi : i<size K) (b : Band K i y) :
    Band K (i+1) (tick K e (U K-i) y) := by
  obtain ⟨enough,_,more⟩ := room big
  have iy : i<U K := by omega
  have bound (v : Nat) (le : v≤W K) : D.s v≤9*(K/45) :=
    D.lowInclusive (u:=K/45) (by omega) le
  have clk : D.s (U K-i-1)≤9*(K/18) :=
    D.lowInclusive (u:=K/18) (by omega) (by change _≤U K;omega)
  have negClk : D.s (U K-i-1+e)≤9*(K/18) :=
    D.lowInclusive (u:=K/18) (by omega) (by change _≤U K;omega)
  have add : D.s (U K-i-1)+D.s i=9*(K/18) := by
    rw [show U K-i-1=U K-1-i by omega]
    exact D.complement (K/18) _ iy
  have short : D.s i≤9*(K/36) := D.lowDigits (K/36) _ hi
  unfold Band at b ⊢
  rw [tick]
  split
  · have := bound y.toNat (by omega)
    omega
  have := bound (-1-y).toNat (by omega)
  omega

theorem bulk {K e : Nat} {y : Int} (big : 9998≤K) (small : e≤1)
    (balance : K%9+1=e ∨ K%9+1=e+9) (lo : -(W K:Int)≤y) (hi : y≤(W K:Int))
    (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int)≤2*z ∧ z≤(K:Int)+1 ∧ Phase (U K-size K) z ∧
      finish K e (U K) y=finish K e (U K-size K) z := by
  obtain ⟨_,wide,more⟩ := room big
  have go (i : Nat) (limit : i≤size K) :
      ∃ z, Band K i z ∧ Phase (U K-i) z ∧ finish K e (U K) y=finish K e (U K-i) z := by
    induction i with
    | zero => exact ⟨y,by unfold Band;omega,ph,rfl⟩
    | succ i ih =>
      obtain ⟨z,b,g,eq⟩ := ih (by omega)
      have pos : 0<U K-i := by omega
      refine ⟨_,bandStep big small limit b,?_,?_⟩
      · rw [show U K-i.succ=U K-i-1 by omega]
        exact tickPhase balance pos g
      rw [eq,show U K-i=(U K-i.succ)+1 by omega,finish]
  obtain ⟨z,b,g,eq⟩ := go (size K) (Nat.le_refl _)
  unfold Band at b
  exact ⟨z,by omega,by omega,g,eq⟩

end Classification.Decimal.PairCycle.Sync

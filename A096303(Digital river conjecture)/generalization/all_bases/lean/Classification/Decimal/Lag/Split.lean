import Classification.Decimal.Lag.History

namespace Classification.Decimal.Lag
open Clock GateBound

/-- The single interval [9R,Q) suffices. The choice of repeat
    count is unrestricted even if row Q itself repeats. -/
theorem splitAtQ : ∃ L, ∀ n≥L, ∀ {u r : Nat} {w : Int}, Scene (n+3) 3 u →
    Run D (n+3) 5 u (Q n) r w →
    w≤((Q n+61*10^(n-1):Nat):Int) ∨ (J n:Int)≤w+((11*(n+3):Nat):Int) := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L+64,?_⟩
  intro n hn u r w s endAt
  have big : 300*n+600<10^n := Reverse.growth D n (by omega)
  have pow : 10^n=10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ=n by omega]
  by_cases high : ∃ j y : Nat, j≤Q n ∧ Run D (n+3) 5 u j r (y:Nat) ∧ J n≤y
  · obtain ⟨j,y,le,p,top⟩ := high
    have size : J n≤10^(n+3) := by rw [eqP];unfold J;omega
    have digits : D.s (10^(n+3)-J n)≤17 := by
      have e : D.s (890*10^n+0)=D.s 890+D.s 0 := D.prefixSum 890 n 0 (D.pow_pos n)
      rw [Nat.add_zero,D.s_zero,Nat.add_zero,digEq 890 (by decide)] at e
      rw [eqP,J,show 1000*10^n-110*10^n=890*10^n by omega,e]
      decide
    obtain ⟨z,q,b⟩ := keep (n+3) (by omega) s (by unfold J;omega) size digits le
      (by rw [eqP];unfold Q;omega) top p (fun t v _ a f => noExtra s endAt a f)
    have := (runUnique endAt q rfl).2.2
    right;omega
  have low := behind s endAt (fun j y le p => by
    by_cases a : y<J n
    · exact a
    exact False.elim (high ⟨j,y,le,p,by omega⟩))
  left
  by_cases top : B n≤w.toNat
  · have g := history s endAt low (by unfold I Q;omega) (Nat.le_refl _) top
    rw [show Q n-I n=10^(n+1) by rw [Nat.pow_succ'];unfold I Q;omega] at g
    have b := g.bound (by omega)
    unfold B at b top;unfold Q;omega
  unfold B at top;unfold Q;omega

end Classification.Decimal.Lag

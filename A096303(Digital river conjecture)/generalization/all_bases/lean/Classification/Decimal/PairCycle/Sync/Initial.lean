import Classification.Decimal.PairCycle.Sync.Bulk
import Classification.Decimal.PairCycle.Sync.Roof

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

/-- A reverse comparison bounds every nonnegative portion. On the
    negative side the update stays above the half-height lower bound,
    and a new positive portion starts below the reverse floor. -/
theorem initialWindow {K e H V t : Nat} {y : Int}
    (big : 9998≤K) (small : e≤1) (balance : K%9+1=e ∨ K%9+1=e+9)
    (rev : D.Rev 1 H V false) (floor : K+1≤H) (time : t≤U K-size K)
    (lo : -(W K:Int)≤y) (hi : y≤(W K:Int)) (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int)≤2*z ∧ z≤(V:Int) ∧ Phase t z ∧
      finish K e (U K) y=finish K e t z := by
  obtain ⟨z,l,u,p,f⟩ := bulk big small balance lo hi ph
  obtain ⟨g,b⟩ := rev 1 (by decide)
  have go (n : Nat) (x : Int) (lim : n≤U K) (stop : t≤n)
      (low : -(K:Int)≤2*x) (top : x≤(g n:Int)) (tag : Phase n x) :
      ∃ w : Int, -(K:Int)≤2*w ∧ w≤(V:Int) ∧ Phase t w ∧ finish K e n x=finish K e t w := by
    induction n generalizing x with
    | zero =>
      have := (b 0).2.1
      rw [show t=0 by omega]
      exact ⟨x,low,by omega,tag,rfl⟩
    | succ n ih =>
      by_cases last : t=n+1
      · have := (b (n+1)).2.1
        rw [last]
        exact ⟨x,low,by omega,tag,rfl⟩
      have bound (i : Nat) (h : i≤U K) : D.s i≤9*(K/18) :=
        D.lowInclusive (u:=K/18) (by omega) h
      have next : Phase n (tick K e (n+1) x) := tickPhase balance (by omega) tag
      rw [finish]
      apply ih _ (by omega) (by omega) _ _ next
      · rw [tick,Nat.add_sub_cancel]
        split
        · have := bound n (by omega)
          omega
        have := bound (n+e) (by omega)
        have := Speed.shortDigits (by omega : 64≤K/18)
          (by omega : (-1-x).toNat≤81*(K/18))
        omega
      rw [tick,Nat.add_sub_cancel]
      split
      · have := (b n).2.2 x.toNat (by omega) (by intro;contradiction)
        unfold ZeroCycle.Short.Radix.F at this
        omega
      have := (b n).1
      omega
  rw [f]
  have := (b (U K-size K)).1
  exact go _ _ (Nat.sub_le _ _) time l (by omega) p

private theorem largeTime {K : Nat} (big : 9998≤K) : 10950≤U K-size K := by
  have a : 10^5≤size K := D.pow_mono (by omega : 5≤K/36)
  have b : 2*size K<U K := D.double (by omega : K/36<K/18)
  omega

theorem seedInput {y : Int} (lo : -(W 9998:Int)≤y) (hi : y≤(W 9998:Int))
    (ph : Phase (U 9998) y) :
    ∃ z : Int, -4999≤z ∧ z≤13526 ∧ Phase 10950 z ∧
      finish 9998 0 (U 9998) y=finish 9998 0 10950 z := by
  obtain ⟨z,l,u,tag,f⟩ := initialWindow (e:=0) (by decide : 9998≤9998) (by decide)
    (by decide) seedRev (by decide) (largeTime (by decide)) lo hi ph
  exact ⟨z,by omega,u,tag,f⟩

end Classification.Decimal.PairCycle.Sync

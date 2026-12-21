import Classification.Decimal.PairCycle.Sync.Copy
import Classification.Decimal.PairCycle.Sync.Orbit
import Classification.Decimal.PairCycle.Sync.Last

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (U W finish)

def SmallFinish := ∀ {k T K e : Nat} {y : Nat → Int},
  Ribbon k T K e y → dist T (y (10^k))≤width k

/-- The translated final interval contains a copy of the previous
    synchronization problem. The portion left after it is deterministic. -/
theorem replay (small : SmallFinish) {k T K e : Nat} (g : Data k T K e)
    (old : PairCycle.Sort.Sync (9*k-1) 0) : PairCycle.Sort.Sync K e := by
  obtain ⟨v,join⟩ := old
  refine ⟨finish K e (offset k T) ((T:Int)+v),?_⟩
  intro x lo hi ph
  obtain ⟨y,r,eq⟩ := ribbon g lo hi ph
  have bounds := last r (small r)
  have room : W (9*k-1)<10^k := D.powStrict (by have := g.big;omega : (9*k-1)/45<k)
  obtain ⟨z,phase,output,whereZ⟩ := copy r (fun t ht => by have := bounds t ht;omega)
  have band := bounds _ (offsetTime g)
  have common := join z (by omega) (by omega) phase
  rw [eq,output,common]

/-- A first tower index with 9k+1 equal to the requested power. -/
private theorem firstIndex {m : Nat} (hm : 1111≤m) :
    ∃ k, 10^100≤k ∧ 9*k+1=10^m := by
  have := power m
  have : 10^102≤10^m := D.pow_mono (by omega : 102≤m)
  exact ⟨10^m/9,by omega,by omega⟩

private theorem tower (small : SmallFinish) (n : Nat) :
    ∃ k, n≤k ∧ 10^100≤k ∧ Shape k ∧ PairCycle.Sort.Sync (9*k-1) 0 := by
  induction n with
  | zero =>
    obtain ⟨k,large,eq⟩ := firstIndex (by decide : 1111≤1111)
    have t : Data 1111 (10^1111) (9*k-1) 0 := by
      refine ⟨Nat.le_refl _,.inl ⟨rfl,rfl,?_,rfl⟩⟩
      rw [← eq]
      omega
    exact ⟨k,Nat.zero_le _,large,.inl eq,replay small t seed⟩
  | succ n ih =>
    obtain ⟨k,lo,large,shape,old⟩ := ih
    have big : 1111≤k := by omega
    have grow : k<10^k := D.grows k
    have t : Data k (9*10^k) (9*10^k-1) 0 :=
      ⟨big,.inr ⟨shape,rfl,by omega,by decide⟩⟩
    exact ⟨10^k,by omega,by omega,.inr ⟨k,large,rfl⟩,replay small t old⟩

theorem cofinal (small : SmallFinish) : PairCycle.Sort.Cofinal := by
  intro L
  obtain ⟨k,lo,large,shape,old⟩ := tower small L
  have grow : k<10^k := D.grows k
  have t : Data k (9*10^k) (9*10^k) 1 :=
    ⟨by omega,.inr ⟨shape,rfl,rfl,by decide⟩⟩
  exact ⟨10^k,by omega,replay small t old⟩

end Classification.Decimal.PairCycle.Sync

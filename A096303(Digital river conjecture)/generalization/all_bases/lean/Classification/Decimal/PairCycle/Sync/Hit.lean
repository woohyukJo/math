import Classification.Decimal.PairCycle.Sync.Word

namespace Classification.Decimal.PairCycle.Sync
open Ascend (Path)

variable {k T K e B i : Nat} {y : Nat → Int}

private theorem lengthBound (hk : 1111≤k) :
    start k*(20*(9*k+9))≤10^k := by
  have high : 300*(k/40)+600<10^(k/40) := Reverse.growth D _ (by omega)
  have cost : 20*(9*k+9)≤10^(k/40+2) := by rw [Nat.pow_add];omega
  apply Nat.le_trans (Nat.mul_le_mul_left (start k) cost)
  unfold start
  rw [← Nat.pow_add]
  exact D.pow_mono (by omega)

/-- Follow the comparison only up to its first crossing of T. Each
    earlier step contributes at most 9k+9 towards the initial gap. -/
private theorem untilHit {x j z : Nat} (g : Word k T K e B y)
    (p : Path 0 i x j z) (lim : j≤T) (top : T≤z)
    (state : (x:Int)=(T:Int)-1-y (B-i))
    (gap : 20*x+10^k≤20*T+i*(20*(9*k+9))) :
    ∃ t, start k≤t ∧ t≤T ∧ y (B-t)<0 := by
  have late (t v : Nat) (high : T≤v) (bound : 20*v+10^k≤20*T+t*(20*(9*k+9))) :
      start k≤t := by
    by_cases early : t<start k
    · have := Nat.mul_lt_mul_of_pos_right early (by omega : 0<20*(9*k+9))
      have := lengthBound g.data.big
      omega
    omega
  induction p with
  | refl i x =>
    exact ⟨i,late i x top gap,lim,by omega⟩
  | @step i x v j z step rest ih =>
    have order := rest.order
    by_cases done : T≤x
    · exact ⟨i,late i x done gap,by omega,by omega⟩
    have mid : inside T (y (B-i)) := by unfold inside;omega
    have rule := g.rule (by omega : i<T) mid
    rw [show dist T (y (B-i))=x by unfold dist;omega] at rule
    have digits : D.s x≤9*k+9 := by
      have := g.complement (by omega : x<T)
      split at this <;> omega
    apply ih lim top (by omega)
    rw [Nat.succ_mul i];omega

theorem hit (g : Word k T K e B y) (time : i≤2)
    (mid : inside T (y (B-i))) (ready : i+1≤dist T (y (B-i)))
    (gap : 20*dist T (y (B-i))+10^k≤20*T) :
    ∃ j, start k≤j ∧ j≤T ∧ y (B-j)<0 := by
  have align : 100 ∣ T := by
    have d : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by have := g.data.big;omega : 2≤k)
    rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact d
    exact Nat.dvd_mul_left_of_dvd d _
  have bound : i≤T := by have := g.bounds;have := g.data.grow;omega
  have good : PairCycle.Ready 0 6 i (dist T (y (B-i))) := by
    unfold PairCycle.Ready;omega
  obtain ⟨j,z,lim,high,path⟩ :=
    PairCycle.exit (.inl ⟨rfl,rfl⟩) (g.tag bound mid) align bound good
  apply untilHit g path lim high
  · unfold inside at mid;unfold dist;omega
  omega

end Classification.Decimal.PairCycle.Sync

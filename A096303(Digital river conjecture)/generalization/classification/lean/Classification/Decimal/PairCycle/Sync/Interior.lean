import Classification.Decimal.PairCycle.Sync.Word

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j t x u : Nat} {y : Nat → Int}

def Interior (T B : Nat) (y : Nat → Int) (i j : Nat) :=
  ∀ t, i≤t → t≤j → inside T (y (B-t))

theorem Word.negStep (g : Word k T K e B y) (time : i<T) (neg : y (B-i)<0) :
    0≤y (B-(i+1)) ∧ dist T (y (B-(i+1)))≤30*k := by
  have := g.data.range
  have := g.data.big
  have := g.data.grow
  have := g.bounds
  have := g.low (B-i) (by omega)
  have clk : D.s (B-(i+1)+e)≤9*(k+2) :=
    D.lowDigits _ _ (by change _<10^(k+2);rw [Nat.pow_add];omega)
  have short := D.s_self (-1-y (B-i)).toNat
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1=B-i by omega,if_neg (by omega)] at eq
  unfold dist;omega

theorem Word.fresh (g : Word k T K e B y) (time : i<T) (out : ¬inside T (y (B-i))) :
    dist T (y (B-(i+1)))≤30*k := by
  have := g.data.big
  have := g.bounds
  by_cases neg : y (B-i)<0
  · exact (g.negStep time neg).2
  have clk : D.s (B-(i+1))≤9*(k+2) :=
    D.lowDigits _ _ (by change _<10^(k+2);rw [Nat.pow_add];omega)
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1=B-i by omega,if_pos (by omega)] at eq
  unfold inside at out
  unfold dist;omega

theorem Word.nonnegative (g : Word k T K e B y) : 0≤y (B-T) := by
  have := g.bounds
  have := g.data.grow
  have cost : D.s (B-T)=1 := by
    have eq : B-T=10^k ∨ B-T=10^(k+1) := by
      have := g.row;rw [Nat.pow_succ'];omega
    rcases eq with a|a <;> rw [a] <;> exact D.powSum _
  by_cases neg : y (B-T+1)<0
  · have v := g.negStep (by omega : T-1<T) (by rw [show B-(T-1)=B-T+1 by omega];exact neg)
    rw [Nat.sub_add_cancel (by omega : 1≤T)] at v
    exact v.1
  have h := g.step (B-T) (by omega)
  rw [tick,if_pos (by omega),Nat.add_sub_cancel,cost] at h;omega

theorem Word.portion (g : Word k T K e B y) (time : j≤T) (mid : inside T (y (B-j))) :
    ∃ i, i≤j ∧ Interior T B y i j ∧ (i=0 ∨ dist T (y (B-i))≤30*k) := by
  induction j with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun t a b => by rw [show t=0 by omega];exact mid,.inl rfl⟩
  | succ j ih =>
    by_cases prev : inside T (y (B-j))
    · obtain ⟨i,lo,p,small⟩ := ih (by omega) prev
      refine ⟨i,by omega,?_,small⟩
      intro t a b
      by_cases last : t=j+1
      · rw [last];exact mid
      exact p t a (by omega)
    exact ⟨j+1,Nat.le_refl _,fun t a b => by rw [show t=j+1 by omega];exact mid,
      .inr (g.fresh time prev)⟩

theorem Word.follow (g : Word k T K e B y) (p : Path 0 i x j u) (hi : j≤T)
    (q : Interior T B y i T) (eq : x=dist T (y (B-i))) :
    u=dist T (y (B-j)) := by
  induction p with
  | refl => exact eq
  | @step t v w m z e tail ih =>
    have := tail.order
    have next := q (t+1) (by omega) (by omega)
    have rule := g.rule (by omega : t<T) (q t (by omega) (by omega))
    rw [eq] at e
    apply ih hi (fun r l u => q r (by omega) u)
    unfold inside at next
    unfold dist at *;omega

theorem Word.lags (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i≤j) (hi : j≤T) (unit : j%10≤2) : dist T (y (B-j))≤j := by
  have := g.data.big
  have div : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by omega : 2≤k)
  have align : 100 ∣ T := by
    rcases g.data.kind with ⟨_,eq,_⟩|⟨_,eq,_⟩
    · rw [eq];exact div
    rw [eq];exact Nat.dvd_mul_left_of_dvd div _
  by_cases ready : j+1≤dist T (y (B-j))
  · obtain ⟨t,z,lim,top,p⟩ := PairCycle.exit (by unfold Mode;decide)
      (g.tag hi (q j lo hi)) align hi (by unfold Ready;omega)
    have eq := g.follow p lim (fun r a b => q r (by omega) b) rfl
    have := p.order
    have a := q t (by omega) lim
    unfold inside at a;unfold dist at eq;omega
  omega

theorem Word.part (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i≤j) (hi : j≤T) : Path 0 i (dist T (y (B-i))) j (dist T (y (B-j))) := by
  induction j with
  | zero => rw [show i=0 by omega];exact .refl _ _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact .refl _ _
    have b := q (j+1) lo hi
    have r := g.rule hi (q j (by omega) (by omega))
    apply (ih (by omega) (by omega)).trans
    apply Path.step _ (.refl _ _)
    unfold inside at b;unfold dist at *;omega

end Classification.Decimal.PairCycle.Sync

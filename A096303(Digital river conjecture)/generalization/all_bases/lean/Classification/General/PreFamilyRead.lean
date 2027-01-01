import Classification.General.PreFamilySqueeze

/-! Enter the last four complete words in a common height interval. The bound applies up to and including the final cut. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def read (b h d k : Nat) (x : Nat → Nat) (t : Nat) :=
  (↑(pivot b h d)+height b k x t).toNat
def bill (b h : Nat) := 2*((b-1)*(h+1))

structure Sheet (b h d g C V k : Nat) (x : Nat → Nat) : Prop where
  room : Room b h d g C V
  ord : Orders b (centre b h d) V k
  long : 4≤h
  span : ∀ i, b^k≤i+4*b^(h+1) → i≤b^k →
    x i+pivot b h d=b^(k+1)+read b h d k x i ∧
    floor b h d k ≤ 2*read b h d k x i ∧
    read b h d k x i ≤ pivot b h d+bill b h
  step : ∀ i, b^k≤i+4*b^(h+1) → i<b^k →
    (x (i+1):Int)=Chart.positive b g i (x i)

namespace Room
variable (a : Room b h d g C V) (ord : Orders b (centre b h d) V k)
include a ord

theorem upper (long : 4≤h) (src : Tail b g k K L x) (fee : size b L≤k)
    (near : b^k≤t+4*b^(h+1)) (last : t≤b^k) :
    height b k x t≤↑(bill b h) := by
  have := a.long ord
  have := (a.height_limit ord).2
  have all (j : Nat) (lim : j≤k) :
      height b k x (t-k+j)≤↑(bill b h+size b L*(k-j):Nat) := by
    induction j with
    | zero =>
      have cap := (src.live (t-k) (by omega) (by omega)).2
      have le := a.cheap ord fee (Nat.le_refl _)
      rw [Nat.add_zero,Nat.sub_zero];omega
    | succ j ih =>
      have prev := ih (by omega)
      have e := a.squeeze ord long src fee (t:=t-k+j) (by omega) (by omega)
      have eq : size b L*(k-j)=size b L*(k-(j+1))+size b L := by
        rw [← Nat.mul_succ,show (k-(j+1)).succ=k-j by omega]
      unfold bill at *
      rw [← Nat.add_assoc];omega
  simpa only [Nat.sub_add_cancel (by omega : k≤t),Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    using all k (Nat.le_refl _)

theorem sheet (long : 4≤h) (fee : size b L≤k) (src : Tail b g k (divisor b) L x) :
    Sheet b h d g C V k x := by
  have := a.long ord
  refine ⟨a,ord,long,?_,fun i l r => src.steps _ (by omega) r⟩
  intro t low top
  have := (src.live t (by omega) top).1
  have := a.clear ord
  have := a.upper ord long src fee low top
  unfold read
  unfold height at *
  omega
end Room
end Sync

end Classification.General.PreFast

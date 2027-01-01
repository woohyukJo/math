import Classification.General.PreHighWatch
import Classification.General.PreHighPeak

/-! Control one fall below the watched level V=bT until time T.
The deficit is signed, so a return above V is detected immediately.
A hypothetical first failure of digit separation is excluded by
induction on the absolute comparison clock. -/
namespace Classification.General.PreHigh

open Reverse

def deficit (b T : Nat) (x : Nat → Int) (t : Nat) := (↑(b*T : Nat):Int)-1-x t

structure Drop (b k T i a : Nat) (x : Nat → Int) : Prop where
  watch : Watch b k T
  cost : b-1+12 ≤ 4*a
  early : i < T
  near : T ≤ i+b^(k-1)
  first : deficit b T x (i+1) ≤ ↑((b-1)*k : Nat)-↑(b-1 : Nat)-a-2
  steps : ∀ t, i ≤ t → t ≤ T+1 → 0 ≤ x t →
    x (t+1) = Chart.positive b a t (x t).toNat

namespace Drop

variable {b k T i a j : Nat} {x : Nat → Int} (d : Drop b k T i a x)
include d

theorem valid (bound : (deficit b T x j).toNat ≤ cap b k) : 0 ≤ x j := by
  have large := d.watch.large
  have small := cap_room d.watch.base d.watch.order
  unfold deficit at bound
  omega

theorem pre (l : i < j) (u : j < T) (live : 0 ≤ deficit b T x j)
    (bound : (deficit b T x j).toNat ≤ cap b k) :
    deficit b T x (j+1) = deficit b T x j + digits b (deficit b T x j).toNat -
      (b-1 : Nat) - a - digits b (T-1-j) := by
  have pos := d.valid bound
  have size := cap_room d.watch.base d.watch.order
  have right := d.near
  have eq := d.watch.before (v:=(deficit b T x j).toNat) u (by omega) pos
    (by unfold deficit at *; omega) (by omega) (d.steps j (by omega) (by omega) pos)
  rw [Int.toNat_of_nonneg live] at eq
  exact eq

theorem post (short : j ≤ 1) (live : 0 ≤ deficit b T x (T+j))
    (bound : (deficit b T x (T+j)).toNat ≤ cap b k) :
    deficit b T x (T+j+1) = deficit b T x (T+j) + digits b (deficit b T x (T+j)).toNat -
      ↑((b-1)*k : Nat)+1-a+digits b j := by
  have pos := d.valid bound
  have size := cap_room d.watch.base d.watch.order
  have left := d.early
  have eq := d.watch.after (v:=(deficit b T x (T+j)).toNat) short pos
    (by unfold deficit at *; omega) (by omega) (d.steps (T+j) (by omega) (by omega) pos)
  rw [Int.toNat_of_nonneg live] at eq
  exact eq

theorem short_bound (hk : k ≤ b/4) (l : i < j) (u : j ≤ T)
    (alive : ∀ t, i < t → t < j → 0 ≤ deficit b T x t) :
    deficit b T x j ≤ ↑((b-1)*k : Nat)-↑(b-1 : Nat)-a-2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : j=i
    · rw [eq]; exact d.first
    have old := ih (by omega) (by omega) (fun t lt ut => alive _ lt (by omega))
    have prev := alive j (by omega) (by omega)
    have digit := short_charge d.watch.base hk d.cost
      (by omega : (deficit b T x j).toNat < (b-1)*k)
    have step := d.pre (by omega : i < j) u prev (by unfold cap; omega)
    omega

theorem long_bound (hk : b/4 < k) (l : i < j) (u : j ≤ T)
    (alive : ∀ t, i < t → t < j → 0 ≤ deficit b T x t) :
    (deficit b T x j).toNat ≤ cap b k := by
  let v := deficit b T x
  let y (n) := (v (T-n)).toNat
  have initial : y (T-(i+1)) ≤ (b-1)*k := by
    have := d.first
    unfold y v
    rw [Nat.sub_sub_self (show i+1≤T from d.early)]
    omega
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have seg : Segment b (-(↑(b-1 : Nat):Int)-a) ((b-1)*k) (T-j) (T-(i+1)) y := by
      intro r low high
      let t := T-(r+1)
      have lt : i < t := by unfold t; omega
      have before : t < j := by unfold t; omega
      have pos := alive _ lt before
      have bound := ih t before lt (by omega) (fun s ls us => alive _ ls (by omega))
      have step := d.pre lt (by omega) pos bound
      rw [show t+1=T-r by unfold t; omega,show T-1-t=r by unfold t; omega] at step
      by_cases endpt : v (T-r) ≤ 0
      · exact .inl (by unfold y; omega)
      refine .inr ⟨y (r+1),Nat.le_refl _,?_⟩
      change (↑(v (T-r)).toNat:Int)+digits b r ≤
        ↑(v t).toNat+↑(digits b (v t).toNat)+_
      unfold v at *
      omega
    have bound := bounded d.watch.base hk d.cost (by omega) seg initial
    unfold y v at bound
    rw [Nat.sub_sub_self u] at bound
    omega

theorem control (l : i < j) (u : j ≤ T)
    (alive : ∀ t, i < t → t < j → 0 ≤ deficit b T x t) :
    (deficit b T x j).toNat ≤ cap b k := by
  by_cases small : k ≤ b/4
  · have := d.short_bound small l u alive
    unfold cap
    omega
  exact d.long_bound (by omega) l u alive

end Drop
end Classification.General.PreHigh

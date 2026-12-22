import Nonary.Excess
import Nonary.Bridge
namespace Nonary

theorem stepDiff {K e i : Nat} (he : K+1=8*9^i+e) (t : Nat) (x : Int) :
    ∃ m : Int, update K e t x = 2*x-t+8*m := by
  unfold update
  split
  · obtain ⟨a,l⟩ := diff x.toNat
    obtain ⟨b,r⟩ := diff t
    exact ⟨a-b,by omega⟩
  obtain ⟨a,l⟩ := diff (-1-x).toNat
  obtain ⟨b,r⟩ := diff (t+e)
  exact ⟨(9^i:Nat)-a-b,by omega⟩

theorem alignedWord {K e k T : Nat} (he : K+1=8*9^k+e) {y : Nat → Int}
    (tr : Trace K e T y) (d : Nat) (hd : d=9*9^k ∨ d=17*9^k) (ht : d+3 ≤ T)
    (i : Nat) (hi : i ≤ d) :
    Aligned i (((8*9^k:Nat):Int)-1-y (d-i)) := by
  let t := d-i
  have eq (n : Nat) (h : n<T) : ∃ m : Int, y n=2*y (n+1)-n+8*m := by
    rw [tr n h]
    exact stepDiff he n _
  obtain ⟨a,l⟩ := eq t (by unfold t;omega)
  obtain ⟨b,r⟩ := eq (t+1) (by unfold t;omega)
  obtain ⟨c,u⟩ := eq (t+2) (by unfold t;omega)
  have z : d%8=1 := by have := powMod k;omega
  have n : t+i=d := by unfold t;omega
  change Aligned i (((8*9^k:Nat):Int)-1-y t)
  refine ⟨(9^k:Nat)-a-2*b-4*c-y (t+3)+t+1-(d/8:Nat),?_⟩
  rw [show t+1+1=t+2 by rfl] at r
  rw [show t+2+1=t+3 by rfl] at u
  omega

theorem lowTrace {k K e T : Nat} (hk : 800 ≤ k) (he : e ≤ 1)
    {P : Nat} (hp : P=9^k) (lo : 8*P-1 ≤ K)
    (hi : K ≤ 8*P) (ht : 17*P < T)
    {y : Nat → Int} (tr : Trace K e T y)
    (lb : ∀ i ≤ T, -((K/2:Nat):Int) ≤ y i)
    (t : Nat) (h : t ≤ 17*P) :
    -(8*(k:Int)+16) ≤ y t ∧ (s t = 1 → -1 ≤ y t) := by
  have big := linear k (by omega)
  have b := lb (t+1) (by omega)
  have c := s_le_of_lt_pow (k+2) t (by rw [Nat.pow_add];omega)
  have d := s_le_of_lt_pow (k+2) (t+e) (by rw [Nat.pow_add];omega)
  have r := s_le_of_lt_pow (k+1) (-1-y (t+1)).toNat (by rw [Nat.pow_succ];omega)
  have := linear k (by omega)
  rw [tr t (by omega)]
  unfold update
  split <;> omega

end Nonary

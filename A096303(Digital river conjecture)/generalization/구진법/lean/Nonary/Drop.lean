import Nonary.Checkpoint
namespace Nonary
open Base

/-- y is the distance below 9^10−1. Encode it by y+844 to stay in Nat. -/
def lowerValue (x : Nat) :=
  if x < 844 then x+86-ds (843-x) else x+7+ds (x-844)

def pick (l a d : Nat) := a+(l+844+8-a%8)%8+8*d
def checkDrop (l a b : Nat) :=
  decide (b ≤ 20000) && decide (b+ds l ≤ a+120) &&
    allN (fun d => decide (b+ds l ≤ lowerValue (pick l a d))) 16

theorem checkedDrop {l a b : Nat} (h : checkDrop l a b=true) :
    b ≤ 20000 ∧ ∀ x ≥ a, x%8=(l+844)%8 → b+s l ≤ lowerValue x := by
  simp only [checkDrop,Bool.and_eq_true,decide_eq_true_eq,ds_eq] at h
  refine ⟨h.1.1,?_⟩
  intro x hx hm
  by_cases near : (x-a)/8 < 16
  · have u := of_decide_eq_true (allN_spec h.2 _ near)
    rwa [show pick l a ((x-a)/8)=x by unfold pick; omega] at u
  have d := s_le_of_lt_pow 4 (843-x) (by change _ < 6561;omega)
  unfold lowerValue
  simp only [ds_eq]
  split <;> omega

def lowerTable (m i : Nat) := (m >>> (14*i))%16384

theorem dropChunk {y : Nat → Int} (a m l r : Nat)
    (init : lowerTable m 0=l) (endpt : lowerTable m 64=r)
    (check : allN (fun j => checkDrop (a+j) (lowerTable m (j+1)) (lowerTable m j)) 64=true)
    (low : (r:Int) ≤ y (a+64)+844)
    (move : ∀ i, a ≤ i → i<a+64 → -844 ≤ y (i+1) →
      (y (i+1)+844).toNat%8=(i+844)%8 ∧
      (20000 ≤ y i+844 ∨
       (lowerValue (y (i+1)+844).toNat : Int) ≤ y i + 844 + s i)) :
    (l:Int) ≤ y a + 844 := by
  have aux (n j : Nat) (e : j+n=64) : (lowerTable m j : Int) ≤ y (a+j)+844 := by
    induction n generalizing j with
    | zero => rw [Nat.add_zero] at e;rw [e,endpt];exact low
    | succ n ih =>
      have b := ih (j+1) (by omega)
      rw [← Nat.add_assoc] at b
      have t := checkedDrop (allN_spec check j (by omega))
      obtain ⟨p,q⟩ := move (a+j) (by omega) (by omega) (by omega)
      have := t.2 _ (by omega) p
      omega
  have := aux 64 0 rfl
  rwa [init,Nat.add_zero] at this
end Nonary

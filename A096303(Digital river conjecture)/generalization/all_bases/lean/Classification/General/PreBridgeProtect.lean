import Classification.General.PreBridgeRun
import Classification.General.PreUnitLiftRetain
import Classification.General.RecoverLarge

/-! Protect a launch of height at least k through the linear delay. Any later negative excursion would leave a final ordinary segment too short to attain its prescribed mark. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

def window (b k M : Nat) (a : Int) := M*((b-1)*k+a.toNat+1)
def Protect (b k M : Nat) (a : Int) :=
  ∀ {s t : Nat} {f : Nat → Int}, (k:Int)≤f s → Run b a s t f →
    ∀ j, s≤j → j≤t → j≤window b k M a → 0≤f j

theorem protect (hb : 2≤b) (a : Int) (M : Nat) :
    ∃ H, ∀ k≥H, Protect b k M a := by
  let K := M*((b-1)+a.toNat+1)+1
  have pos : 0<K := Nat.succ_pos _
  obtain ⟨N,keep⟩ := retention hb a pos
  refine ⟨b^N,?_⟩
  intro k hk s t f initial run j l r short
  have one := Nat.pow_pos (n:=N) (by omega : 0<b)
  have large := Nat.le_mul_of_pos_left k pos
  obtain ⟨n,high,lo,hi⟩ := PreNearby.Spread.Model.bracket hb (Nat.le_trans hk large)
  have enough : b^n/K≤k := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ _) (by rw [Nat.mul_comm];exact lo)) pos
  have lim : window b k M a ≤ K*k := by
    have := Nat.le_mul_of_pos_right a.toNat (by omega : 0<k)
    unfold window K
    rw [Nat.add_mul,Nat.mul_assoc M]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
  exact (keep n high (A:=a) (Z:=k) (hi:=j) (Int.le_refl _) (by omega) enough l
    (by omega) initial (fun i h g => run i h (by omega)) j l (Nat.le_refl _)).1

namespace Cell
variable (h : Cell b k a p c d x t)
include h

theorem live (guard : Protect b k M a) (delay : PreUnitDelay.Delayed b a allow w M)
    (width : w≤16) (ok : allow p) (hk : 1≤k)
    (high : (k:Int)≤rel b k x s) : ∀ j, s≤j → j≤t → 0≤rel b k x j := by
  intro j l r
  apply Int.le_of_not_gt
  intro neg
  have endpt := h.final_value
  have lt : j<t := by
    by_cases e : j=t
    · subst j;omega
    omega
  obtain ⟨i,li,ri,bad,after⟩ := Recover.last_run lt neg endpt.1
  have late : window b k M a ≤ i+1 := by
    apply Nat.le_of_not_gt;intro e
    have := guard high (fun u a c => h.run u (by omega) c) i (by omega)
      (Nat.le_of_lt ri) (by omega)
    omega
  obtain ⟨path,phase⟩ := h.portion (j:=i+1) after
  have stop : t≤b^(k-1+1) := by rw [Nat.sub_add_cancel hk];exact h.times.2
  have limit := delay late ri stop (h.fresh ri bad) path ok phase
  have hb := h.hb
  have small := Nat.mul_le_mul_right (b^(k-1)) width
  have wide := Nat.mul_le_mul_right (b^(k-1)) hb
  rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel hk] at wide
  omega
end Cell

end Classification.General.PreBridge

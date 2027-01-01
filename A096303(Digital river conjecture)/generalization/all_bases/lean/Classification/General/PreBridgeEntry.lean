import Classification.General.PreBridgeLaunch

/-! A negative input just after the cut. The formula works at either clock zero or clock one. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

theorem prefix_phase (hb : 2≤b) (hm : m<b) :
    Chart.Normal b a ⟨s,↑(m*b^n+v:Nat)⟩ p ↔ Chart.Normal b (a+m) ⟨s,↑v⟩ p := by
  have val := digits_mod hb (m*b^n)
  rw [digits_shift hb,digits_small hb _ hm] at val
  have eq : Chart.phase a ⟨s,↑(m*b^n+v:Nat)⟩ % ↑(b-1) =
      Chart.phase (a+m) ⟨s,↑v⟩ % ↑(b-1) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show Chart.phase a ⟨s,↑(m*b^n+v:Nat)⟩-Chart.phase (a+m) ⟨s,↑v⟩ =
        (↑(m*b^n : Nat):Int)-m by simp only [Chart.phase]; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,val]
  unfold Chart.Normal
  rw [eq]

def inc (b v : Nat) := v+digits b v

theorem Cell.after (h : Cell b k a p c d x t) (lt : j<t)
    (neg : x (b^k+j)+1+v=b^k) :
    Cell.rel b k x (j+1)=↑((b-1)*k:Nat)+a-2-↑(inc b v)-↑(digits b j) := by
  have hb := h.hb
  have small : j<b^k := Nat.lt_of_lt_of_le lt h.times.2
  have val := digits_complement (by omega : 2≤b) k v (by omega)
  rw [show b^k-1-v=x (b^k+j) by omega] at val
  have clock := digits_prefix (by omega : 2≤b) 1 k j small
  rw [Nat.one_mul,digits_small (by omega) 1 (by omega)] at clock
  have e := h.path (b^k+j) (by omega) (by omega)
  unfold Chart.positive at e
  rw [clock] at e
  unfold Cell.rel inc
  rw [← Nat.add_assoc];omega

theorem Cell.miss (h : Cell b k a p c d x t) (ht : 2≤t)
    (l : c.lead=0) (g : c.gain=0) (pos : 0<c.miss) :
    Cell.rel b k x 1=↑((b-1)*k:Nat)+(a-2-↑(inc b (c.miss-1))) := by
  have init := h.init
  rw [l,g,Nat.sub_zero,Nat.add_zero] at init
  have eq := h.after (j:=0) (by omega) (v:=c.miss-1) (by
    change x (b^k)+1+(c.miss-1)=b^k
    change x (b^k)+c.miss=b^k at init
    omega)
  simp only [digits_zero,Nat.zero_add,Int.ofNat_zero,Int.sub_zero] at eq
  exact eq.trans (by omega)

theorem tail {e : Int} (hb : 3≤b)
    (src : ∃ H, ∀ k≥H, ∃ v : Nat, (v:Int)=↑((b-1)*k:Nat)+e ∧
      Chart.Normal b a ⟨s,v⟩ p ∧ (k≤v → SuccessAt b a s v)) :
    ∃ Z : Nat, ∀ v : Nat, Z≤v → Chart.Normal b a ⟨s,v⟩ p → SuccessAt b a s v := by
  obtain ⟨H,h⟩ := src
  let K := H+e.natAbs
  obtain ⟨z,eq,norm,_⟩ := h K (by unfold K;omega)
  have high : K≤z := by
    have := Nat.mul_le_mul_right K (by omega : 2≤b-1)
    have : e.natAbs≤K := by unfold K;omega
    omega
  refine ⟨z,?_⟩
  intro v lo ok
  have modeq := normal_mod norm ok
  have dvd : b-1 ∣ v-z := by
    rw [show v-z=((v:Int)-z).natAbs by omega]
    exact near_dvd (k:=v) ⟨by omega,by omega,modeq⟩
  obtain ⟨r,wid⟩ := dvd
  obtain ⟨w,formula,_,pass⟩ := h (K+r) (by unfold K;omega)
  rw [Nat.mul_add] at formula
  have := Nat.le_mul_of_pos_left r (by omega : 0<b-1)
  rw [show v=w by omega]
  exact pass (by omega)

end Classification.General.PreBridge

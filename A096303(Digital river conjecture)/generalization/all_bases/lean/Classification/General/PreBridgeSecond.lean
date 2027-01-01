import Classification.General.PreBridgeBefore
import Classification.General.PreBridgeGrid

/-! The clock-two output is exactly the common prefix plus the image of the initial low deficit. All signs are proved in the actual cell. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

open Spread
variable {r e H D i : Nat} {T : Model b n} {f : Nat → Int}

theorem Cell.second (h : Cell b k a p c d x t)
    (ht : 2≤t) (lead : c.lead=n+1) (hit : c.miss=0)
    (hm : m<b) (shape : Fits T m c.gain a) (low : T.lower≤v)
    (small : ∀ i≤n, T.V i v<b^r) (sign : 0≤T.R v)
    (eq : (↑((b-1)*k:Nat):Int)=↑(m*b^r:Nat)+↑v+offset b n c.gain a) :
    Cell.rel b k x 2=↑(m*b^r:Nat)+T.Y v := by
  have hb := h.hb
  have zero := h.initial ht lead hit hm shape low small eq (Nat.le_refl _)
  rw [Nat.sub_self,Nat.sub_zero] at zero
  have past := h.after (j:=0) (v:=m*b^r+T.V n v) (by omega) (by rwa [Nat.add_zero])
  rw [Cell.add (by omega) hm (small n (Nat.le_refl _)),digits_zero] at past
  have last := T.step n (Nat.le_refl _) v low
  rw [shape.step,shifts,if_neg (Nat.lt_irrefl _)] at last
  have key : Cell.rel b k x 1 = -1-T.R v := by
    rw [Model.R,shape.diff]
    unfold inc at past
    rw [Nat.zero_add] at past
    omega
  have val : x (b^k+1)+1+(T.R v).toNat=b^k := by
    unfold Cell.rel at key;omega
  have out := h.after (by omega : 1<t) val
  rw [show 1+1=2 by rfl,digits_small (by omega) 1 (by omega)] at out
  rw [Model.Y,shape.base]
  unfold inc at out
  omega

theorem choose_order (hb : 5≤b) (O : Int) (hq : (↑v:Int)≥↑((b-1)*H:Nat)+O.natAbs)
    (congr : (↑v+(O+↑m))%↑(b-1)=0) (r : Nat) :
    ∃ k≥H, (↑((b-1)*k:Nat):Int)=↑(m*b^r:Nat)+↑v+O := by
  let g : Int := ↑(m*b^r:Nat)+↑v+O
  have good : g%↑(b-1)=0 := by
    unfold g
    rw [show (↑(m*b^r:Nat):Int)+v+O=↑v+(O+↑(m*b^r:Nat)) by omega,
      Int.add_emod,Int.add_emod O,← Int.ofNat_emod (m*b^r),
      shift_mod (by omega) m r,Int.ofNat_emod,← Int.add_emod O (↑m),← Int.add_emod,congr]
  have low : (↑((b-1)*H:Nat):Int)≤g := by unfold g;omega
  have dvd : b-1 ∣ g.toNat := by
    apply Nat.dvd_of_mod_eq_zero
    have nz : 0≤g := by omega
    rw [← Int.ofNat_inj,Int.ofNat_emod,Int.toNat_of_nonneg nz,good];rfl
  obtain ⟨k,hk⟩ := dvd
  exact ⟨k,Nat.le_of_mul_le_mul_left (by omega : (b-1)*H≤(b-1)*k) (by omega),
    by change (↑((b-1)*k:Nat):Int)=g;omega⟩

end Classification.General.PreBridge

import Classification.General.RadixShiftCell
import Classification.General.RadixTwoLists

/-! A one-clock translation gives the adjacent-group passage directly. The terminal comparison spends one extra matched cell and removes the translation with a single digit bound. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

namespace Forward
variable {a : Nat} {v : Nat → Nat}

def Ample (b h : Nat) := 5*(b*(h+1))<b^(h+1)

theorem high (hb : 2≤b) : ∃ H, ∀ h≥H, Room b h ∧ Ample b h := by
  obtain ⟨I,r⟩ := Reverse.relative_bound hb 0 (by decide : 0<2)
  obtain ⟨J,t⟩ := affine_pow hb (5*b) 0
  refine ⟨I+J+5*PreTrack.reserve b+26,?_⟩
  intro h large
  have enough : level b h≤b*(h+1) := Nat.mul_le_mul_right _ (Nat.sub_le b 1)
  have ample : Ample b h := by
    have := t (h+1) (by omega)
    rwa [Nat.add_zero,Nat.mul_assoc] at this
  have lower : h+1≤level b h := Nat.le_mul_of_pos_left _ (by omega : 0<b-1)
  exact ⟨⟨by omega,r _ (by omega),by unfold Ample at ample;omega⟩,ample⟩

theorem attained (hb : 2≤b) (cap : a+1≤b) (amp : Ample b h)
    (path : PreFast.Path b (a+1) p 0 v) (small : q<b) (done : Safe b h (q+1) v) :
    q*b^(h+1)≤v ((q+1)*b^h) := by
  apply Nat.le_of_not_gt;intro below
  have lim : v ((q+1)*b^h)<b^(h+2) := by
    rw [Nat.pow_succ'];exact Nat.lt_of_lt_of_le below (Nat.mul_le_mul_right _ (by omega))
  have mass := digits_power_bound hb lim
  have step := path.step ((q+1)*b^h) (by omega)
  rw [Chart.positive] at step
  have le := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
  have := Nat.le_mul_of_pos_right b (by omega : 0<h+1)
  rw [Nat.mul_succ (b-1) (h+1)] at mass
  rw [Safe,level,localHeight,Nat.add_zero,Nat.succ_mul q (b^(h+1))] at done
  rw [show (q+1)*b^h+0+1=(q+1)*b^h+1 by omega] at done
  unfold Ample at amp
  omega

theorem deadline (price : PreTrack.Price b g a) (cap : a+1≤b)
    (words : PreMesh.Words b g (c.Group (Price.next c i)))
    (path : PreFast.Path b (a+1) p 0 v) (ok : c.Group i p)
    (long : c.len≤h) (room : Room b h) (amp : Ample b h) (small : q<b) :
    q*b^(h+1)≤v ((q+1)*b^h) := by
  have run (j : Nat) (le : j≤b) : Safe b h j v := by
    induction j with
    | zero => simp only [Safe,localHeight,Nat.zero_mul,Int.ofNat_zero];omega
    | succ j ih => exact cell price words path ok long room le (ih (by omega))
  exact attained price.hb cap amp path small (run _ small)

theorem fast (price : PreTrack.Price b g a) (cap : a+1≤b)
    (words : PreMesh.Words b g (c.Group (Price.next c i)))
    (live : PreFast.Live b (a+1) (c.Group i)) : Physical.Pre.Fast b (a+1) (c.Group i) := by
  obtain ⟨H,go⟩ := high price.hb
  obtain ⟨B,normal⟩ := live
  refine ⟨H+c.len,B,?_⟩
  intro h late j _ lt p x ok tag large steps
  have start : ↑(x 0).toNat=x 0 := Int.toNat_of_nonneg (by omega)
  obtain ⟨v,initial,path⟩ := normal (by decide : 0≤2) ok (by omega : B≤(x 0).toNat)
    (by rwa [start])
  have eq (t : Nat) (le : t≤(j+1)*b^h) : (v t:Int)=x t := by
    induction t with
    | zero => rwa [initial]
    | succ t ih =>
      have same := ih (by omega)
      rw [path.step _ (Nat.zero_le _),steps _ le (by omega),← same,Int.toNat_ofNat]
  obtain ⟨ready,space⟩ := go h (by omega)
  have out := deadline price cap words path ok (by omega) ready space lt
  exact ⟨_,Nat.le_refl _,by rw [← eq _ (Nat.le_refl _)];exact Int.ofNat_le.mpr out⟩
end Forward

end Classification.General.Radix

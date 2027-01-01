import Classification.General.PreFast

/-! A single deficit before the last step determines the affine map in the scale parameter. No launch threshold is required at this step. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

def Final (b g : Nat) (allow : Int → Prop) (π : Int) (k lo : Nat) (x : Nat → Nat) :=
  ∃ p, allow p ∧ roll b (b^k) p=π%↑(b-1) ∧ Source b g k p lo x

def Deficit (b k : Nat) (x : Nat → Nat) (u : Nat) :=
  x (b^k)+1+u=b^(k+1)

def charge (b g u : Nat) := (u:Int)+digits b u+2-↑(b-1:Nat)-g

theorem Deficit.step (hb : 2≤b) (f : Final b g allow π k lo x)
    (endpt : Deficit b k x u) (live : lo≤b^k) :
    (x (b^k+1):Int)=↑(b^(k+1):Nat)+↑((b-1)*k:Nat)-charge b g u := by
  obtain ⟨_,_,_,_,_,_,_,run⟩ := f

  unfold Deficit at endpt
  have digit := digits_complement hb (k+1) u (by omega)
  rw [show b^(k+1)-1-u=x (b^k) by omega,Nat.mul_succ] at digit
  have step := run.step (b^k) live
  rw [Chart.positive,WidePrice.digit_one hb] at step
  unfold charge;omega

theorem Deficit.residue (hb : 2≤b) (f : Final b g allow π k lo x)
    (endpt : Deficit b k x u) (live : lo≤b^k) :
    charge b g u%↑(b-1)=((g:Int)-2-2*π)%↑(b-1) := by
  obtain ⟨q,_,tag,_,_,_,_,run⟩ := f
  have norm := (run.advance hb live).initial
  change Chart.phase _ _ % _=roll b (b^k) q at norm
  rw [tag,Int.emod_eq_emod_iff_emod_sub_eq_zero] at norm
  have dvd := Int.dvd_of_emod_eq_zero norm
  have mul : (↑(b-1:Nat):Int) ∣ (↑(b^(k+1):Nat):Int)-↑(b^k:Nat) := by
    refine ⟨↑(b^k:Nat),?_⟩
    rw [← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul,Nat.pow_succ']
    have := Nat.le_mul_of_pos_left (b^k) (by omega : 0<b)
    omega
  have dig : (↑(b-1:Nat):Int) ∣ (digits b u:Int)-u := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,digits_mod hb]
  have sum := Int.dvd_sub (Int.dvd_add dig (Int.dvd_add (Int.dvd_sub mul dvd) (Int.dvd_sub mul dvd)))
    (Int.dvd_refl (↑(b-1:Nat):Int))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  unfold Deficit at endpt
  simp only [Chart.phase] at sum
  have eq : charge b g u-((g:Int)-2-2*π)=
      ((digits b u:Int)-u)+2*((↑(b^(k+1):Nat)-↑(b^k:Nat))-
      (↑(x (b^k))-↑(b^k:Nat)+g-1-π))-↑(b-1:Nat) := by
    unfold charge;omega
  rw [eq,show ∀ z : Int, 2*z=z+z from fun z => by omega]
  exact sum

end Classification.General.PreFast

import Classification.General.PreExtractClock

/-! Trim the positive excess on the h preceding inputs. Throughout the six words the translated height is nonnegative and its excess is at most twice the digit cost of one word. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

namespace Scale
variable (a : Scale b l h d g M L) (w : Pattern b d e v)
include a w

omit w in
theorem change (path : Trace b h g e M allow z)
    (start : b^(h-1)-h*h≤t) (stop : t<b^(h-1)) (near : b^(h-1)≤t+b^(2*l+1)) :
    z (t+1)≤↑(bill b l) ∨ z (t+1)+↑h≤z t := by
  have hb := a.base
  have hb' : 2≤b := by omega
  have low := a.wide
  have price : PreResetInner.coeff b g e≤0 := by
    have := a.price;unfold PreResetInner.coeff;omega
  have charge := digits_complement hb' (h-1) (b^(h-1)-1-t) (by omega)
  rw [show b^(h-1)-1-(b^(h-1)-1-t)=t by omega,Nat.mul_sub,Nat.mul_one] at charge
  have bound := digits_power_bound hb' (by omega : b^(h-1)-1-t<b^(2*l+1))
  rw [Nat.mul_succ,Nat.mul_left_comm] at bound
  have growth := Nat.mul_le_mul_left (b-1) low.1
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_two] at growth
  have level := Nat.mul_le_mul_right h (by omega : 8≤b-1)
  have eq := path.move t start stop
  by_cases pos : 0≤z t
  · have := path.upper t start stop
    have := a.room.2.2.1
    have cost := digits_power_bound hb' (by omega : (z t).toNat<b^(2*l+1))
    rw [Nat.mul_succ,Nat.mul_left_comm] at cost
    rw [PreResetInner.step,if_pos pos,Chart.positive] at eq
    exact .inr (by omega)
  rw [PreResetInner.step,if_neg pos] at eq
  left
  rw [bill,Nat.mul_succ];omega

theorem upper_word (path : Trace b h g e M allow z) (q5 : q≤5) (small : i≤b^(l+1)) :
    z (origin b l h v q+i)≤↑(bill b l) := by
  let E := origin b l h v q+i
  let T := E-h
  obtain ⟨left,right,near⟩ := a.inside w q5 small
  change b^(h-1)-h*h+h≤E at left
  change E<b^(h-1) at right
  change b^(h-1)≤T+b^(2*l+1) at near
  have eq : T+h=E := Nat.sub_add_cancel (by omega)
  have init := path.upper T (by omega) (by omega)
  have all (j : Nat) (hj : j≤h) :
      z (T+j)≤↑(bill b l) ∨ z (T+j)+↑(j*h:Nat)≤↑(M*h:Nat) := by
    induction j with
    | zero => exact .inr (by simpa using init)
    | succ j ih =>
      have prev := ih (by omega)
      have move := a.change path (t:=T+j) (by omega) (by omega) (by omega)
      rw [show T+j.succ=T+j+1 by omega,Nat.succ_mul]
      omega
  have result := all h (Nat.le_refl _)
  rw [eq] at result
  have := Nat.mul_le_mul_right h (by have := a.wide;omega : M≤h)
  exact show z E≤_ by omega

theorem read (path : Trace b h g e M allow z) (q5 : q≤5) (small : i≤b^(l+1)) :
    (word b l h d v z q i:Int)=↑(pivot b l d)+z (origin b l h v q+i) ∧
    word b l h d v z q i≤pivot b l d+bill b l := by
  obtain ⟨l',r,_⟩ := a.inside w q5 small
  have low := path.lower _ (by omega : b^(h-1)-h*h≤origin b l h v q+i) r
  have := a.upper_word w path q5 small
  have := a.error
  have eq : L+(b-1)*h=(b-1)*(l+1)+(b-d)+pivot b l d := a.balance
  unfold word;omega
end Scale

end Classification.General.PreFast.Extract

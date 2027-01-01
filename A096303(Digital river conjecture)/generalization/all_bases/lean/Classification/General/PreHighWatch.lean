import Classification.General.PreHighLow
import Classification.General.BarrierSpeed

/-! A two-row counting barrier. On the progression of admissible
heights it is enough to check the one inequality in Safe. Only the
row immediately below the line needs the actual phase information. -/
namespace Classification.General.PreHigh

open Matched

variable {r : Obstruction.Row} {b q i a t k T : Nat} {p x y : Int}

def Safe (b a t : Nat) (x : Int) :=
  (↑(b*t : Nat) : Int)+2 ≤ x + b + a

theorem ordinary (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (price : PreTail.low r+3 ≤ a) (cap : a ≤ r.b)
    (ok : Group r i p) (tag : Chart.Normal r.b a ⟨t,x⟩ p)
    (safe : Safe r.b a t x) (pos : 0 ≤ x)
    (step : y = Chart.positive r.b a t x.toNat)
    (under : x.toNat/r.b ≤ t) : Safe r.b a (t+1) y := by
  let q := x.toNat/r.b
  let u := x.toNat%r.b
  have eq : r.b*q+u=x.toNat := Nat.div_add_mod _ _
  have rem : u < r.b := Nat.mod_lt _ (by omega)
  have state : digits r.b x.toNat = digits r.b q+u := digits_eq (by omega) _
  rw [Chart.positive,state] at step
  unfold Safe at *
  rw [Nat.mul_succ]
  have near : t ≤ q+2 := by
    apply Nat.le_of_not_gt
    intro low
    have h := Nat.mul_le_mul_left r.b (by omega : q+3 ≤ t)
    rw [Nat.mul_add,Nat.mul_comm _ 3] at h
    omega
  have cost := digits_add_le r.b q (t-q)
  rw [Nat.add_sub_of_le under,digits_small (by omega) (t-q) (by omega)] at cost
  change q ≤ t at under
  rcases (by omega : t=q ∨ t=q+1 ∨ t=q+2) with h|h|h
  · have same : r.b*t=r.b*q := by rw [h]
    omega
  · have next : r.b*t=r.b*q+r.b := by rw [h,Nat.mul_succ]
    apply Int.le_of_not_gt
    intro bad
    let z := u+a-2
    have high : a ≤ z+2 := by unfold z; omega
    have small : 2*z < r.b-1 := by unfold z; omega
    have diff : (r.b-1)*q+q=r.b*q := by
      rw [← Nat.succ_mul,show (r.b-1).succ=r.b by omega]
    apply no_middle hr price ok tag high small
    unfold PreTail.residue Chart.phase
    dsimp only
    rw [show x-(t:Int)+a-1=↑(z+(r.b-1)*q : Nat) by unfold z; omega,
        ← Int.ofNat_emod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have next : r.b*t=r.b*q+2*r.b := by rw [h,Nat.mul_add,Nat.mul_comm _ 2]
  omega

/-- The two clocks T and bT have one fewer and exactly k trailing
zero digits, respectively. The order can be as small as three. -/
structure Watch (b k T : Nat) : Prop where
  base : 128 ≤ b
  order : 3 ≤ k
  shape : ∃ m : Nat, 0 < m ∧ ¬ b ∣ m ∧ T=m*b^(k-1) ∧ b*T=m*b^k

theorem decrement (hb : 2 ≤ b) (unit : ¬ b ∣ q) :
    digits b (q-1)+1=digits b q := by
  have pos := Nat.emod_pos_of_not_dvd unit
  have cap := Nat.mod_lt q (by omega : 0 < b)
  have div := Nat.div_add_mod q b
  rw [show q-1=b*(q/b)+(q%b-1) by omega,digits_digit hb _ _ (by omega),digits_eq hb q]
  omega

theorem broken (hb : 128 ≤ b) (pos : 1 ≤ a)
    (high : t < x.toNat/b) (step : y = Chart.positive b a t x.toNat)
    (unsafeStep : ¬ Safe b a (t+1) y) :
    ∃ k T, Watch b k T ∧ t < T ∧ T ≤ t+b^(k-1) ∧ b*T ≤ x.toNat ∧
      y < ↑(b*T : Nat) ∧
      (↑(b*T : Nat) : Int)-1-y ≤ ↑((b-1)*k : Nat)-↑(b-1 : Nat)-a-2 := by
  have base : 2 ≤ b := by omega
  obtain ⟨l,m,mp,unit,after,close,below,_,low⟩ := Barrier.highest_boundary base high
  let T := m*b^l
  change t<T at after
  have start : b*T ≤ x.toNat :=
    Nat.le_trans (Nat.mul_le_mul_left _ below) (Nat.mul_div_le _ _)
  have pred := decrement base unit
  have clock := digits_before_boundary base mp l (T-1-t) (by change T ≤ _ at close; omega)
  rw [show m*b^l-1-(T-1-t)=t by change T-1-(T-1-t)=t; omega] at clock
  rw [Chart.positive,digits_eq base x.toNat] at step
  unfold Safe at unsafeStep
  rw [Nat.mul_succ] at unsafeStep
  have gate := Nat.mul_le_mul_left b after
  rw [Nat.mul_succ] at gate
  have floor : (↑(b*T : Nat):Int)+1+a-↑((b-1)*l : Nat) ≤ y := by
    have := Nat.zero_le (x.toNat%b)
    omega
  have wide : 2 ≤ l := by
    by_cases short : l ≤ 1
    · have bound := Nat.mul_le_mul_left (b-1) short
      omega
    omega
  refine ⟨l+1,T,⟨hb,by omega,m,mp,unit,?_,?_⟩,after,?_,start,by omega,?_⟩
  · rw [Nat.add_sub_cancel]
  · unfold T
    rw [Nat.mul_left_comm,← Nat.pow_succ']
  · rw [Nat.add_sub_cancel]
    exact close
  rw [Nat.mul_succ]
  omega

namespace Watch

variable {h j : Nat} (w : Watch b k T)
include w

theorem large : b^k ≤ b*T := by
  obtain ⟨m,mp,_,_,eq⟩ := w.shape
  rw [eq]
  exact Nat.le_mul_of_pos_left _ mp

theorem room (hbq : q < b) (short : T < q*b^h) : T+2 ≤ q*b^h := by
  obtain ⟨m,mp,_,clock,_⟩ := w.shape
  have base := w.base
  have pos : 0 < b := by omega
  have order := w.order
  have big : b^(k-1) ≤ T := by rw [clock]; exact Nat.le_mul_of_pos_left _ mp
  have high : k-1 ≤ h := by
    apply Nat.le_of_not_gt
    intro near
    have h1 := Nat.pow_le_pow_right pos near
    have h2 := Nat.mul_lt_mul_of_pos_right hbq (Nat.pow_pos (n:=h) pos)
    rw [← Nat.pow_succ'] at h2
    omega
  have left : b^(k-1) ∣ T := by rw [clock]; exact Nat.dvd_mul_left _ _
  have right := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b high) q
  have diff := Nat.le_of_dvd (Nat.sub_pos_of_lt short) (Nat.dvd_sub right left)
  have size := Nat.pow_le_pow_right pos (by omega : 1 ≤ k-1)
  rw [Nat.pow_one] at size
  omega

theorem before {v : Nat}
    (low : t < T) (span : T ≤ t+b^(k-1))
    (pos : 0 ≤ x) (input : x+(v:Int)+1=↑(b*T : Nat)) (small : v < b^k)
    (step : y = Chart.positive b a t x.toNat) :
    (↑(b*T : Nat):Int)-1-y =
      (v:Int)+digits b v-(b-1 : Nat)-a-digits b (T-1-t) := by
  have base : 2 ≤ b := by have := w.base; omega
  obtain ⟨m,mp,_,clock,place⟩ := w.shape
  have state := digits_before_boundary base mp _ _ small
  rw [← place,show b*T-1-v=x.toNat by omega] at state
  have time := digits_before_boundary base mp (k-1) (T-1-t) (by omega)
  rw [← clock,show T-1-(T-1-t)=t by omega] at time
  have size : (b-1)*(k-1)+(b-1)=(b-1)*k := by
    have := w.order
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  unfold Chart.positive at step
  omega

theorem after {v : Nat} (short : j ≤ 1)
    (pos : 0 ≤ x) (input : x+(v:Int)+1=↑(b*T : Nat)) (small : v < b^k)
    (step : y = Chart.positive b a (T+j) x.toNat) :
    (↑(b*T : Nat):Int)-1-y =
      (v:Int)+digits b v-↑((b-1)*k : Nat)+1-a+digits b j := by
  have base : 2 ≤ b := by have := w.base; omega
  have order := w.order
  obtain ⟨m,mp,unit,clock,place⟩ := w.shape
  have state := digits_before_boundary base mp _ _ small
  rw [← place,show b*T-1-v=x.toNat by omega] at state
  have size := pow_grows base (k-1)
  have time := digits_prefix base m (k-1) j (by omega)
  rw [← clock] at time
  have := decrement base unit
  unfold Chart.positive at step
  omega

end Watch

end Classification.General.PreHigh

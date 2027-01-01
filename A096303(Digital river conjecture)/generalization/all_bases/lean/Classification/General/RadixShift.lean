import Classification.General.RadixPaired
import Classification.General.PreFastReady

/-! Move the physical clock one step ahead. The digit cost can rise by at most one, so the translated cells dominate a signed comparison at one lower price. -/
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

def localHeight (b h q : Nat) (v : Nat → Nat) (t : Nat) :=
  (v (q*b^h+t+1):Int)-↑(q*b^(h+1):Nat)

theorem time_cost (hb : 2≤b) (small : q<b) (lt : t<b^h) :
    digits b (q*b^h+t+1)≤q+digits b t+1 := by
  have := digits_add_le b (q*b^h+t) 1
  rwa [digits_prefix hb q h _ lt,digits_small hb q small,digits_small hb 1 (by omega)] at this

theorem before (hb : 2≤b) (small : q≤b) (pos : 0<q)
    (low : -↑(b^(h+1):Nat)≤(w:Int)-↑(q*b^(h+1):Nat))
    (high : (w:Int)-↑(q*b^(h+1):Nat)<0) :
    digits b w+digits b (-1-((w:Int)-↑(q*b^(h+1):Nat))).toNat=
      q-1+(b-1)*(h+1) := by
  let x := (-1-((w:Int)-↑(q*b^(h+1):Nat))).toNat
  have fit : x<b^(h+1) := by unfold x;omega
  have := digits_before_boundary hb pos (h+1) x fit
  rw [show q*b^(h+1)-1-x=w by unfold x;omega,digits_small hb (q-1) (by omega)] at this
  exact this

theorem phase (hb : 2≤b) (path : PreFast.Path b (a+1) p 0 v) (q h t : Nat) :
    Chart.Normal b a ⟨t,localHeight b h q v t⟩ ((2:Int)^(q*b^h+1)*p) := by
  have norm := (path.advance hb (Nat.zero_le (q*b^h+t+1))).initial
  unfold Chart.Normal at *
  rw [← Int.mul_assoc,← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,
    ← Int.ofNat_mul,← Nat.pow_add,show t+(q*b^h+1)=q*b^h+t+1 by omega,Int.natCast_pow,
    Int.ofNat_two,← norm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-↑(q*b^h:Nat),?_⟩
  rw [Int.mul_neg,← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left (q*b^h) (by omega : 0<b)
  simp only [Chart.phase,localHeight,Nat.pow_succ',Nat.mul_left_comm q b]
  omega

theorem step (hb : 2≤b) (path : PreFast.Path b (a+1) p 0 v) (small : q<b) (lt : t<b^h)
    (high : localHeight b h q v t<↑(b^(h+1):Nat))
    (low : -↑(b^(h+1):Nat)≤localHeight b h q v t) :
    PreNext.step b (h+1) a t (localHeight b h q v t)≤localHeight b h q v (t+1) := by
  have cost := time_cost hb small lt
  have next := path.step (q*b^h+t+1) (Nat.zero_le _)
  rw [Chart.positive] at next
  unfold localHeight at *
  rw [show q*b^h+(t+1)=q*b^h+t+1 by omega,PreNext.step]
  split
  · rename_i pos
    let y := ((v (q*b^h+t+1):Int)-↑(q*b^(h+1):Nat)).toNat
    have hz := digits_prefix hb q (h+1) y (by unfold y;omega)
    rw [show q*b^(h+1)+y=v (q*b^h+t+1) by unfold y;omega,digits_small hb q small] at hz
    unfold Chart.positive
    unfold y at hz;omega
  rename_i neg
  have pos : 0<q := by by_cases zero : q=0;subst q;simp at neg;omega
  have := before hb (Nat.le_of_lt small) pos low (by omega)
  omega

theorem after (hb : 2≤b) (path : PreFast.Path b (a+1) p 0 v) (small : q<b) (h l : Nat) :
    PreNext.Control b h ((b-1)*(h+1)) l (b^h)
      (fun t => localHeight b h q v t-↑(b^(h+1):Nat)) := by
  intro t _ lt low
  dsimp only at low ⊢
  have cost := time_cost hb small lt
  have next := path.step (q*b^h+t+1) (Nat.zero_le _)
  rw [Chart.positive] at next
  unfold localHeight at *
  rw [show q*b^h+(t+1)=q*b^h+t+1 by omega]
  have := digits_power_bound hb lt
  constructor
  · intro pos;rw [Nat.mul_succ];omega
  intro neg
  have eq : (v (q*b^h+t+1):Int)-↑(q*b^(h+1):Nat)-↑(b^(h+1):Nat)=
      (v (q*b^h+t+1):Int)-↑((q+1)*b^(h+1):Nat) := by rw [Nat.succ_mul];omega
  rw [eq] at neg low ⊢
  have left := before hb small (Nat.succ_pos q) low neg
  rw [Nat.mul_succ] at left
  rw [Nat.succ_mul] at left ⊢
  omega
end Forward

end Classification.General.Radix

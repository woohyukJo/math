import Classification.General.PreNextStage

/-! Exact arithmetic in a simple cell. The upper digit can be
removed through an entire borrow from the leading digit. If the
local value is nonnegative there is also a crude estimate across
the next pivot. -/
namespace Classification.General.PreNext

variable {b a k q t u T W : Nat} {p : Int} {x : Nat → Int} {allow : Int → Prop}

private theorem clock_lt (hq : q < b) (ht : t < b^k) : q*b^k+t < b^(k+1) := by
  rw [Nat.pow_succ']
  have := Nat.mul_le_mul_right (b^k) (by omega : q+1 ≤ b)
  rw [Nat.succ_mul] at this
  omega

namespace Launch
variable (run : Launch b a (k+1) p x)
include run

theorem local_step (hb : 2 ≤ b) (hq : q < b) (ht : t < b^k)
    (low : -↑(b^(k+1):Nat) ≤ piece b k q x t)
    (high : piece b k q x t < ↑(b^(k+1):Nat)) :
    piece b k q x (t+1)=step b (origin k q) a t (piece b k q x t) := by
  have path := run.steps _ (clock_lt hq ht)
  by_cases zero : q=0
  · subst q
    simpa only [piece,Nat.zero_mul,Nat.zero_add,Int.ofNat_zero,Int.sub_zero,
      origin,if_pos rfl] using path
  have clock : digits b (q*b^k+t)=q+digits b t := by
    rw [digits_prefix hb _ _ _ ht,digits_small hb q hq]
  have space := Nat.le_mul_of_pos_left (b^(k+1)) (by omega : 0 < q)
  let z := piece b k q x t
  have val : x (q*b^k+t)=↑(q*b^(k+1):Nat)+z := by unfold z piece; omega
  change -_ ≤ z at low
  change z < _ at high
  have pos : 0 ≤ x (q*b^k+t) := by omega
  rw [step,if_pos pos,Chart.positive,clock] at path
  change x (q*b^k+(t+1))-↑(q*b^(k+1):Nat)=step b (origin k q) a t z
  rw [← Nat.add_assoc,origin,if_neg zero,step]
  split
  · have same : (x (q*b^k+t)).toNat=q*b^(k+1)+z.toNat := by omega
    have fit : z.toNat < b^(k+1) := by omega
    rw [same,digits_prefix hb _ _ _ fit,digits_small hb q hq] at path
    unfold Chart.positive
    omega
  have fit : (-1-z).toNat < b^(k+1) := by omega
  have same : (x (q*b^k+t)).toNat=q*b^(k+1)-1-(-1-z).toNat := by omega
  have digit := digits_before_boundary hb (by omega : 0 < q) _ _ fit
  rw [digits_small hb (q-1) (by omega)] at digit
  rw [same] at path
  omega

theorem drift (hb : 2 ≤ b) (hq : q < b) (ht : t < b^k)
    (positive : 0 ≤ piece b k q x t) :
    piece b k q x t-↑((b-1)*(k+1):Nat) ≤ piece b k q x (t+1) ∧
    (piece b k q x t < 2*↑(b^(k+1):Nat) →
      piece b k q x (t+1) ≤ piece b k q x t+↑(jump b a k)) := by
  have time := clock_lt hq ht
  have path := run.steps _ time
  unfold piece at *
  rw [← Nat.add_assoc]
  rw [step,if_pos (by omega),Chart.positive] at path
  have := digits_power_bound hb time
  refine ⟨by omega,?_⟩
  intro small
  have cap : (x (q*b^k+t)).toNat < b^(k+3) := by
    have prod := Nat.mul_le_mul_left b hb
    have := Nat.mul_le_mul_right (b^(k+1)) (by omega : q+2 ≤ b*b)
    rw [Nat.add_mul] at this
    rw [show k+3=2+(k+1) by omega,Nat.pow_add,Nat.pow_two]
    omega
  have := digits_power_bound hb cap
  unfold jump
  omega

theorem control (hb : 2 ≤ b) (hq : q < b) :
    Control b k (2*((b-1)*(k+2))) 0 (b^k) (piece b k q x) := by
  intro t _ ht low
  have size := Nat.mul_le_mul_left (b-1) (show k+1 ≤ k+2 by omega)
  constructor
  · intro pos
    have := (run.drift hb hq ht pos).1
    omega
  intro neg
  rw [run.local_step hb hq ht low (by omega),step,if_neg (by omega)]
  have len : k+1 ≤ origin k q := by unfold origin; split <;> omega
  have := Nat.mul_le_mul_left (b-1) len
  rw [Nat.mul_succ] at this
  omega

theorem after (hb : 2 ≤ b) (hq : q < b) (i : Nat) :
    Control b k ((b-1)*(k+1)) i (b^k)
      (fun t => piece b k q x t-↑(b^(k+1):Nat)) := by
  intro t _ ht low
  dsimp only at *
  have live : 0 ≤ piece b k q x t := by omega
  constructor
  · intro pos
    have := (run.drift hb hq ht live).1
    omega
  intro below
  have small : (piece b k q x t).toNat < b^(k+1) := by omega
  have digit := digits_complement hb _ _ small
  rw [Nat.mul_succ] at digit
  rw [run.local_step hb hq ht (by omega) (by omega),step,if_pos live,Chart.positive,
    show (-1-(piece b k q x t-↑(b^(k+1):Nat))).toNat=
      b^(k+1)-1-(piece b k q x t).toNat by omega]
  omega

end Launch
end Classification.General.PreNext

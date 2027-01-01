import Classification.General.RecoverStrip
import Classification.General.ExitDeficit
import Classification.General.PeakUpper

/-! Apply the recovery comparison at coefficient a to a true path at
a+η. The extra contribution to the translated path is nonnegative and
divisible by b-1. Thus the deficit has an upper step at a, with its
residue preserved. -/
namespace Classification.General.Recover

def Within (b : Nat) (x y : Int) :=
  x ≤ y ∧ x%↑(b-1) = y%↑(b-1)

def phase (r : Obstruction.Row) (i t : Nat) : Int :=
  ↑(2^(i+t)*r.x : Nat)

def fresh (b K u : Nat) (a p : Int) : Int :=
  (K:Int)-2-2*((p-u-a)%↑(b-1))-a-digits b u

def tail (b K j : Nat) (a : Int) (v : Nat) : Int :=
  v+(digits b v : Int)+1-K-a+digits b j

structure Process (r : Obstruction.Row) (a : Int) (K W t i R : Nat)
    (v : Nat → Int) : Prop where
  first : v t < 0
  clock : t < W
  entry : ∀ j, t ≤ j → j < W → v j < 0 →
    v (j+1) ≤ fresh r.b K (W-1-j) a (phase r i j)
  pre : ∀ j, t ≤ j → j < W → 0 ≤ v j →
    Within r.b (v (j+1)) (Chart.positive r.b (-a) (W-1-j) (v j).toNat)
  post : ∀ j, j < R → 0 ≤ v (W+j) →
    Within r.b (v (W+j+1)) (tail r.b K j a (v (W+j)).toNat)
  tags : ∀ j, t ≤ j → j ≤ W+R →
    (v j-(W:Int)+j-a+2)%↑(r.b-1) = (-phase r i j)%↑(r.b-1)

variable {r : Obstruction.Row} {a : Int} {E R k W t i η j : Nat} {x : Nat → Int}

namespace Run

variable (h : Run r a E R k W t i η x)
include h

theorem phase_eq (l : t ≤ j) (u : j ≤ W+R) :
    (x j-j+(a+η)-1)%↑(r.b-1) = phase r i j%↑(r.b-1) := by
  have e := h.norm l u
  rw [phase,Nat.add_comm i j,Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^j),
    Int.natCast_pow,Int.ofNat_two]
  exact e

theorem step (l : t ≤ j) (u : j < W+R) :
    Within r.b (deficit W η x (j+1)) (deficit W η x j -
      digits r.b (x j + η).toNat - a + digits r.b j) := by
  let z := (x j).toNat
  have pos := h.nonneg l (by omega)
  have mz : (x j+η).toNat = z+η := by unfold z; omega
  have eq := h.rule _ l u pos
  unfold Chart.positive at eq
  have increase := PeakWord.digit_translate h.pivot.hb z η
  have shift : (↑(r.b-1 : Nat) : Int) ∣
      ((digits r.b (z+η) : Int)-digits r.b z-η) := by
    have h1 := ExitEval.digit_dvd h.pivot.hb (z+η)
    have h2 := ExitEval.digit_dvd h.pivot.hb z
    rw [show ((digits r.b (z+η) : Int)-digits r.b z-η) =
      ((digits r.b (z+η) : Int)-↑(z+η : Nat))-((digits r.b z : Int)-z) by omega]
    exact Int.dvd_sub h1 h2
  rw [mz]
  change x (j+1) = (z:Int) + digits r.b z + (a+η) - digits r.b j at eq
  have ze : (z:Int) = x j := Int.toNat_of_nonneg pos
  have diff : deficit W η x (j+1) -
      (deficit W η x j - digits r.b (z+η) - a + digits r.b j) =
      (digits r.b (z+η) : Int)-digits r.b z-η := by unfold deficit; omega
  refine ⟨by omega,?_⟩
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,diff]
  exact Int.emod_eq_zero_of_dvd shift

theorem label (l : t ≤ j) (u : j ≤ W+R) :
    (deficit W η x j - (W:Int)+j-a+2)%↑(r.b-1) = (-phase r i j)%↑(r.b-1) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show deficit W η x j - (W:Int)+j-a+2 - -phase r i j =
      phase r i j - (x j-j+(a+η)-1) by unfold deficit; omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,h.phase_eq l u]

theorem inject (l : t ≤ j) (u : j < W) (fall : deficit W η x j < 0) :
    deficit W η x (j+1) ≤ fresh r.b ((r.b-1)*k) (W-1-j) a (phase r i j) := by
  let w := (x j+η).toNat-W
  have bound := h.near l (by omega : j ≤ W+R)
  have nonneg := h.nonneg l (by omega : j ≤ W+R)
  unfold deficit at fall
  have above : W ≤ (x j+η).toNat := by omega
  have high := h.pivot.after above (by omega)
  have clock := h.pivot.before u (h.clock l (by omega)).1
  have residue : (phase r i j - ↑(W-1-j : Nat) - a)%↑(r.b-1) =
      (↑(w%(r.b-1)) : Int) := by
    rw [Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show phase r i j - ↑(W-1-j : Nat) - a - ↑w =
      phase r i j - (x j-j+(a+η)-1) by unfold w; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,h.phase_eq l (by omega)]
  have q1 := Nat.mod_le w (r.b-1)
  have q2 := Nat.mod_le (digits r.b w) (r.b-1)
  rw [digits_mod h.pivot.hb] at q2
  have step := (h.step l (by omega : j < W+R)).1
  unfold deficit at step ⊢
  unfold fresh
  rw [residue]
  unfold w at *
  omega

theorem lower_digits (l : t ≤ j) (u : j < W+R) (below : 0 ≤ deficit W η x j) :
    digits r.b (x j+η).toNat + digits r.b (deficit W η x j).toNat + 1 =
      digits r.b W + (r.b-1)*k := by
  have low := h.nonneg l (by omega : j ≤ W+R)
  have fit := h.near l (by omega : j ≤ W+R)
  unfold deficit at *
  have eq : ((W:Int)-1-x j-η).toNat = W-1-(x j+η).toNat := by omega
  rw [eq]
  exact h.pivot.before (by omega) (by omega)

theorem process : Process r a ((r.b-1)*k) W t i R (deficit W η x) := by
  refine ⟨by have := h.above; unfold deficit; omega,h.early,(fun _ => h.inject),?_,?_,(fun _ => h.label)⟩
  · intro j l u below
    have clock := h.pivot.before u (h.clock l (by omega)).1
    have digit := h.lower_digits l (by omega) below
    have eq : Chart.positive r.b (-a) (W-1-j) (deficit W η x j).toNat =
        deficit W η x j - digits r.b (x j + η).toNat - a + digits r.b j := by
      unfold Chart.positive
      omega
    rw [eq]
    exact h.step l (by omega)
  intro j lt below
  have l : t ≤ W+j := by have := h.early; omega
  have clock := h.pivot.after (Nat.le_add_right W j) (h.clock l (by omega)).2
  rw [Nat.add_sub_cancel_left] at clock
  have digit := h.lower_digits l (by omega) below
  have eq : tail r.b ((r.b-1)*k) j a (deficit W η x (W+j)).toNat =
      deficit W η x (W+j) - digits r.b (x (W+j)+η).toNat - a + digits r.b (W+j) := by
    unfold tail
    omega
  rw [eq]
  exact h.step l (by omega)

end Run
end Classification.General.Recover

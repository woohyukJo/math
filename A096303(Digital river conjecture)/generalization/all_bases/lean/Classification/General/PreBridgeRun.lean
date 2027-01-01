import Classification.General.PreBridgeCell

/-! Ordinary motion above the cell floor and a linear bound at every fresh entry. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

namespace Cell
variable (h : Cell b k a p c d x t)
include h

omit h in
def rel (b k : Nat) (x : Nat → Nat) (j : Nat) := (x (b^k+j):Int)-↑(b^k:Nat)

theorem norm (hj : j≤t) : Chart.Normal b a ⟨j,rel b k x j⟩ p := by
  simpa only [rel,Int.natCast_pow] using h.phase hj

theorem run : Run b a 0 t (rel b k x) := by
  intro j _ hj live
  have hb := h.hb
  have top := h.finish.below (b^k+j) (by omega) (by omega)
  unfold rel at live
  have v := Matched.digits_remove (b:=b) (k:=k) (by omega) (Nat.dvd_refl (b^k))
    (t:=x (b^k+j)) (by omega) (by omega)
  have u := Matched.digits_remove (b:=b) (k:=k) (by omega) (Nat.dvd_refl (b^k))
    (t:=b^k+j) (by omega) (by have := h.times;omega)
  rw [Nat.add_sub_cancel_left] at u
  have e := h.path (b^k+j) (by omega) (by omega)
  unfold Chart.positive at e
  rw [v,u] at e
  unfold rel Chart.positive
  rw [← Nat.add_assoc,show ((x (b^k+j):Int)-↑(b^k:Nat)).toNat=x (b^k+j)-b^k by omega]
  omega

theorem portion (live : ∀ i, j≤i → i≤t → 0≤rel b k x i) :
    ExactPortion b a j t (fun i => (rel b k x i).toNat) ∧
    PortionPhase b a j t (fun i => (rel b k x i).toNat) p := by
  refine ⟨?_,?_⟩
  · intro i l r
    dsimp only
    rw [Int.toNat_of_nonneg (live _ (by omega) r)]
    exact h.run _ (by omega) r (live _ l (by omega))
  intro i l r
  dsimp only
  rw [Int.toNat_of_nonneg (live _ l r)]
  exact h.norm r

theorem fresh (hj : j<t) (neg : rel b k x j<0) :
    (rel b k x (j+1)).toNat≤(b-1)*k+a.toNat := by
  unfold rel at *
  have bound := digits_power_bound (b:=b) (by have := h.hb;omega)
    (by omega : x (b^k+j)<b^k)
  have e := h.path (b^k+j) (by omega) (by omega)
  unfold Chart.positive at e
  rw [← Nat.add_assoc];omega

theorem final_value : 0≤rel b k x t ∧
    PreUnitRecord.Seen b k 1 (fun i => (rel b k x i).toNat) t d ∧
    b^k≤(rel b k x t).toNat+b^(k-1) := by
  have := h.finish.value
  have := h.finish.clock
  have := h.sizes
  unfold PreUnitRecord.Seen rel
  rw [Nat.one_mul]
  dsimp only
  omega
end Cell

end Classification.General.PreBridge

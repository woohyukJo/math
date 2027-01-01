import Classification.General.WideRecoverCharge
import Classification.General.RecoverLarge

/-! Transfer from a reverse estimate to DigitWitness §3. The last
crossing may occur on the very last input before the pivot clock.
In this case the decreasing-clock portion has length zero. -/
namespace Classification.General.WideRecover

/-- A reverse-clock trajectory may have length zero. No phase of the
initial value is specified and the largest admissible input is K+b. -/
def Estimate (b : Nat) (A : Int) (K : Nat) : Prop :=
  ∀ {lo hi : Nat} {f : Nat → Nat}, f lo ≤ K+b → lo ≤ hi → hi-lo ≤ K →
    (∀ j, lo ≤ j → j < hi →
      (f (j+1):Int) ≤ Chart.positive b (-A) (hi-1-j) (f j)) →
    f hi < 16*b*K

def gap (Y : Nat) (x : Nat → Int) (j : Nat) : Int := (Y:Int)-1-x j

variable {b k Y t j : Nat} {A : Int} {x : Nat → Int}

namespace Trial

variable (h : Trial b k Y t A x)
include h

/-- An arbitrary later crossing below Y re-enters the same budget. -/
theorem entry (l : t ≤ j) (u : j < Y) (above : gap Y x j < 0) :
    (gap Y x (j+1)).toNat ≤ (b-1)*k+b := by
  have nonneg := h.nonneg l (by omega : j ≤ Y+20*b)
  have near := h.near l (by omega : j ≤ Y+20*b)
  have early := h.pivot.before u (h.clock l (by omega)).1
  unfold gap at *
  have high := h.pivot.after (t:=(x j).toNat) (by omega) (by omega)
  have eq := h.rule _ l (by omega) nonneg
  rw [Chart.positive] at eq
  have := h.lower
  omega

theorem state (l : t ≤ j) (u : j < Y+20*b) (below : 0 ≤ gap Y x j) :
    digits b (x j).toNat + digits b (gap Y x j).toNat + 1 =
      digits b Y + (b-1)*k := by
  have live := h.nonneg l (by omega : j ≤ Y+20*b)
  have fit := h.near l (by omega : j ≤ Y+20*b)
  unfold gap at *
  rw [show ((Y:Int)-1-x j).toNat=Y-1-(x j).toNat by omega]
  exact h.pivot.before (by omega) (by omega)

theorem pre (l : t ≤ j) (u : j < Y) (below : 0 ≤ gap Y x j) :
    gap Y x (j+1) = Chart.positive b (-A) (Y-1-j) (gap Y x j).toNat := by
  have clock := h.pivot.before u (h.clock l (by omega)).1
  have place := h.state l (by omega) below
  have pos := h.nonneg l (by omega : j ≤ Y+20*b)
  have eq := h.rule _ l (by omega) pos
  unfold Chart.positive at *
  unfold gap at *
  omega

theorem post (u : j < 20*b) (below : 0 ≤ gap Y x (Y+j)) :
    gap Y x (Y+j+1) = gap Y x (Y+j) + digits b (gap Y x (Y+j)).toNat + 1 -
      ↑((b-1)*k : Nat) - A + digits b j := by
  have l : t ≤ Y+j := by have := h.before; omega
  have clock := h.pivot.after (Nat.le_add_right Y j) (h.clock l (by omega)).2
  rw [Nat.add_sub_cancel_left] at clock
  have place := h.state l (by omega) below
  have pos := h.nonneg l (by omega : Y+j ≤ Y+20*b)
  have eq := h.rule _ l (by omega) pos
  unfold Chart.positive at eq
  unfold gap at *
  omega

/-- Apply the reverse estimate only to the last uninterrupted stretch
below Y that ends at the pivot clock itself. -/
theorem at_cut (estimate : Estimate b A ((b-1)*k)) (below : 0 ≤ gap Y x Y) :
    (gap Y x Y).toNat < 16*b*((b-1)*k) := by
  have high : gap Y x t < 0 := by unfold gap; have := h.above; omega
  obtain ⟨j,l,u,prev,live⟩ := Recover.last_run h.before high below
  have size := h.late
  apply estimate (f:=fun i => (gap Y x i).toNat) (lo:=j+1) (hi:=Y)
    (h.entry l u prev) u (by omega)
  intro i li ui
  rw [Int.toNat_of_nonneg (live (i+1) (by omega) ui)]
  rw [h.pre (by omega) ui (live i li (by omega))]
  exact Int.le_refl _

theorem recover (estimate : Estimate b A ((b-1)*k)) :
    ∃ s, Y ≤ s ∧ s ≤ Y+20*b ∧ (Y:Int) ≤ x s ∧ ∀ j, t ≤ j → j ≤ s → 0 ≤ x j := by
  apply Classical.byContradiction
  intro none
  have start := h.before
  have live (j : Nat) (short : j ≤ 20*b) : 0 ≤ gap Y x (Y+j) := by
    apply Int.le_of_not_gt
    intro neg
    unfold gap at neg
    exact none ⟨Y+j,by omega,by omega,by omega,
      fun i lo hi => h.nonneg lo (by omega)⟩
  have small := h.at_cut estimate (live 0 (Nat.zero_le _))
  exact consumed (v:=fun i => gap Y x (Y+i)) h.base h.order h.lower live small
    (fun j short => by
      dsimp only
      rw [← Nat.add_assoc,h.post short (live j (by omega))]
      exact Int.le_refl _)

end Trial

/-- A phase-free reverse estimate suffices for recovery without any
upper assumption on the order k of the carry. -/
theorem recover_of_estimate (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (cap : A ≤ b) (data : ∀ K ≥ b^2, Estimate b A K) : Law b A := by
  intro k Y t x level div nd early late above inside fall rule
  have h : Trial b k Y t A x :=
    ⟨⟨by omega,by omega,div,nd⟩,hb,level,cost,cap,early,late,above,inside,fall,rule⟩
  exact h.recover (data _ (wide_height hb level))

end Classification.General.WideRecover

import Classification.General.ExitTerminal
import Classification.General.StartCriterion

/-! The final cell is selected by the phase at its first clock.
The normalized phase at entry determines this index. The signed
height at the cut also determines the same residue. -/
namespace Classification.General.ExitEval

open Matched

variable {b v h g t i s k η : Nat} {r : Obstruction.Row} {a p : Int} {x : Nat → Int}

def Selected (r : Obstruction.Row) (g k : Nat) :=
  k < r.ell ∧ (k+r.b^3)%r.groups=g

def Fits (r : Obstruction.Row) (a : Int) (k v : Nat) :=
  (↑(r.b^3 : Nat)+a-2-v) % ↑(r.b-1) = ↑(2^k*r.x : Nat) % ↑(r.b-1)

/-- The entry test uses the clock-zero index i. After the time prefix
at s, it is the phase at s which selects the terminal height. -/
theorem selected (hr : r ∈ Obstruction.rows) (level : 8 ≤ h) (clock : s+r.b^3=r.b^h)
    (index : i%r.groups = g) : Selected r g ((s+i)%r.ell) := by
  refine ⟨Nat.mod_lt _ (Obstruction.row_period hr).pos,?_⟩
  have div := Obstruction.groups_dvd_width hr level
  rw [← Nat.mod_add_mod,Nat.mod_mod_of_dvd _ (Obstruction.row_groups hr).2.1,
    Nat.mod_add_mod,show s+i+r.b^3 = r.b^h+i by omega,← Nat.mod_add_mod,
    Nat.mod_eq_zero_of_dvd div,Nat.zero_add,index]

theorem at_clock (hr : r ∈ Obstruction.rows)
    (normal : Chart.Normal r.b a ⟨s,p⟩ ↑(2^i*r.x : Nat)) :
    (p-(s:Int)+a-1)%↑(r.b-1) = ↑(2^((s+i)%r.ell)*r.x : Nat)%↑(r.b-1) := by
  rw [← Int.ofNat_emod,return_mod (Obstruction.row_period hr).hit,Int.ofNat_emod,
    Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^s),Int.natCast_pow,Int.ofNat_two]
  exact normal

theorem aligned_at (hr : r ∈ Obstruction.rows) (clock : s+r.b^3=r.b^h)
    (miss : x s < ↑(r.b^h : Nat))
    (normal : Chart.Normal r.b (a+η) ⟨s,x s⟩ ↑(2^i*r.x : Nat))
    (fit : Fits r a ((s+i)%r.ell) v) :
    Aligned r.b η (debt (r.b^h) (x s)) v := by
  have eq := fit.trans (at_clock hr normal).symm
  apply Int.dvd_of_emod_eq_zero
  rw [show ((debt (r.b^h) (x s) : Int)-η-v) =
    (↑(r.b^3 : Nat)+a-2-v)-(x s-↑s+(a+η)-1) by unfold debt; omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,eq]

theorem phase_at (hb : 2 ≤ b) (miss : Miss b a (b^h) t x)
    (live : t ≤ s) (stop : s ≤ b^h)
    (positive : ∀ j, t ≤ j → j ≤ s → 0 ≤ x j)
    (norm : Chart.Normal b a ⟨t,x t⟩ p) : Chart.Normal b a ⟨s,x s⟩ p := by
  let y (j) := (x j).toNat
  have eq (j) (l : t ≤ j) (u : j ≤ s) : (y j : Int) = x j :=
    Int.toNat_of_nonneg (positive j l u)
  have path : ExactPortion b a t s y := by
    intro j l u
    rw [eq _ (by omega) u,miss.2 _ l (by omega) (positive j l (by omega))]
  have phase := path.phase hb (p:=p) (by rw [eq _ (Nat.le_refl _) live]; exact norm)
    s live (Nat.le_refl _)
  rwa [eq s live (Nat.le_refl _)] at phase

theorem finish (hr : r ∈ Obstruction.rows) (level : 8 ≤ h) (clock : s+r.b^3=r.b^h)
    (shift : η < r.b) (live : t ≤ s) (miss : Miss r.b (a+η) (r.b^h) t x)
    (positive : ∀ j, t ≤ j → j ≤ s → 0 ≤ x j)
    (norm : Chart.Normal r.b (a+η) ⟨t,x t⟩ ↑(2^i*r.x : Nat))
    (fit : Fits r a ((s+i)%r.ell) v)
    (test : wins r.b a η (r.b^3) v = true)
    (lower : (s:Int)+(↑(r.b^3 : Nat)-1-v) ≤ x s+η) : False := by
  have hb := (Obstruction.row_radix hr).1
  have top := miss.1 s live (by omega)
  have same := aligned_at hr clock top (phase_at (by omega) miss live (by omega) positive norm) fit
  have sub : Miss r.b (a+η) (r.b^h) s x :=
    ⟨fun j l u => miss.1 _ (by omega) u,fun j l u => miss.2 _ (by omega) u⟩
  exact impossible hb (by omega) shift
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) clock sub test
    (by unfold debt; omega) same

end Classification.General.ExitEval

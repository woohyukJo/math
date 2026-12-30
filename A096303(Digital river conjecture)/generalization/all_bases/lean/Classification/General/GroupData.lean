import Classification.General.Alignment
import Classification.General.Chart
import Classification.General.ObstructionData

/-! The groups of a checked obstruction row are the index classes
modulo gcd(ℓ,b^8). They are well defined on the stable lift, even when
the digit modulus has an even factor. -/
namespace Classification.General

theorem Chart.Normal.congr {b : Nat} {A p q : Int} {s : Chart.State}
    (h : Chart.Normal b A s p) (he : p % ↑(b-1) = q % ↑(b-1)) : Chart.Normal b A s q := by
  unfold Chart.Normal at h ⊢
  rw [h, Int.mul_emod, he, ← Int.mul_emod]

namespace Obstruction

def Row.groups (r : Row) : Nat := r.table.second.length

variable {r : Row}

/-- Read the group count from the gcd already checked by the kernel. -/
theorem row_groups (hr : r ∈ rows) :
    0 < r.groups ∧ r.groups ∣ r.ell ∧ r.groups ∣ r.b^8 := by
  have h := row_metadata hr
  simp only [Row.metadata, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, eq⟩, _⟩, _⟩ := h
  have hℓ := (row_cycle hr).1
  rw [Row.groups, ← eq]
  exact ⟨Nat.gcd_pos_of_pos_left _ (by omega), Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

theorem groups_dvd_width (hr : r ∈ rows) {h : Nat} (hh : 8 ≤ h) : r.groups ∣ r.b^h :=
  Nat.dvd_trans (row_groups hr).2.2 (Nat.pow_dvd_pow _ hh)

theorem row_period (hr : r ∈ rows) : LeastKey (r.b-1) r.x r.x r.ell := by
  obtain ⟨hℓ, ret, earlier⟩ := row_cycle hr
  have mod : r.x % (r.b-1) = r.x := by
    have := congrArg (fun x => x % (r.b-1)) ret
    dsimp only at this
    rw [Nat.mod_mod, ret] at this
    exact this.symm
  refine ⟨by omega, ret.trans mod.symm, ?_⟩
  intro n hn hit
  by_cases h : n < r.ell
  · have := earlier n hn h
    omega
  omega

/-- Equality of the lifted phases at any common clock identifies the
indices modulo the cycle length. Cancel the initial power by a full
return, without assuming two is invertible modulo b-1. -/
theorem row_index_eq (hr : r ∈ rows) {t i j : Nat}
    (he : 2^(t+i)*r.x % (r.b-1) = 2^(t+j)*r.x % (r.b-1)) : i % r.ell = j % r.ell := by
  have period := row_period hr
  have ordered (u v : Nat) (hu : u ≤ v)
      (hh : 2^(t+u)*r.x % (r.b-1) = 2^(t+v)*r.x % (r.b-1)) : u % r.ell = v % r.ell := by
    let z := r.ell*(t+u)-(t+u)
    have ge := Nat.le_mul_of_pos_left (t+u) period.pos
    have left : z+(t+u) = 0+r.ell*(t+u) := by unfold z; omega
    have right : z+(t+v) = v-u+r.ell*(t+u) := by unfold z; omega
    have delayed := congrArg (fun x => 2^z*x % (r.b-1)) hh
    dsimp only at delayed
    rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
        ← Nat.pow_add, ← Nat.pow_add, left, right, return_add period.hit,
        return_add period.hit, Nat.pow_zero, Nat.one_mul] at delayed
    have zero := Nat.mod_eq_zero_of_dvd ((period.return_iff _).mp delayed.symm)
    calc
      u % r.ell = (u+(v-u)%r.ell) % r.ell := by rw [zero, Nat.add_zero]
      _ = v % r.ell := by rw [Nat.add_mod_mod, Nat.add_sub_of_le hu]
  rcases Nat.le_total i j with h | h
  · exact ordered i j h he
  exact (ordered j i h he.symm).symm

/-- A normalized label with a representative in the checked period. -/
def HasGroup (r : Row) (A : Int) (s : Chart.State) (g : Nat) : Prop :=
  ∃ k < r.ell, k % r.groups = g ∧ Chart.Normal r.b A s ↑(2^k*r.x : Nat)

theorem hasGroup_of_normal (hr : r ∈ rows) {A : Int} {s : Chart.State} {k : Nat}
    (hn : Chart.Normal r.b A s ↑(2^k*r.x : Nat)) : HasGroup r A s (k % r.groups) := by
  have hp := row_period hr
  refine ⟨k%r.ell, Nat.mod_lt _ hp.pos, Nat.mod_mod_of_dvd _ (row_groups hr).2.1, hn.congr ?_⟩
  rw [← Int.ofNat_emod, ← Int.ofNat_emod, return_mod hp.hit]

theorem HasGroup.unique (hr : r ∈ rows) {A : Int} {s : Chart.State} {i j : Nat}
    (hi : HasGroup r A s i) (hj : HasGroup r A s j) : i = j := by
  obtain ⟨u, _, rfl, hu⟩ := hi
  obtain ⟨v, _, rfl, hv⟩ := hj
  have he : 2^(s.clock+u)*r.x % (r.b-1) = 2^(s.clock+v)*r.x % (r.b-1) := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod, Int.ofNat_emod, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc,
        Int.ofNat_mul (2^s.clock), Int.ofNat_mul (2^s.clock), Int.natCast_pow, Int.ofNat_two]
    unfold Chart.Normal at hu hv
    exact hu.symm.trans hv
  have hd := (row_groups hr).2.1
  rw [← Nat.mod_mod_of_dvd u hd, row_index_eq hr he, Nat.mod_mod_of_dvd _ hd]

end Obstruction
end Classification.General

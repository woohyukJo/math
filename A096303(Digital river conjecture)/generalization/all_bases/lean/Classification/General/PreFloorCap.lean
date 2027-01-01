import Classification.General.PreFloorUpper

/-! MeshPassage §2. During the final V=b^((h-2)/2) clocks every
output above the crossing allowance comes from a strict decrease.
A fresh upward crossing cannot exceed that allowance. -/
namespace Classification.General.PreFloor
open Matched GroupTiming

variable {b h lo hi t q : Nat} {A p : Int} {x : Nat → Nat}

theorem descent (hb : 128 ≤ b) (hh : 16 ≤ h) (price : A ≤ ↑b)
    (path : ExactPortion b A lo (b^h) x) (l : lo ≤ t) (u : t < b^h)
    (late : b^h-1-t < b^((h-2)/2))
    (peak : x t < b^(h+1)+b^((h-2)/2))
    (high : b^(h+1)+(b-1)*(h+1)+A.toNat < x (t+1)) :
    x (t+1) < x t := by
  have base : 2 ≤ b := by omega
  by_cases below : x t < b^(h+1)
  · have := path.growth base l u below
    omega
  have space := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : (h-2)/2 ≤ h+1)
  have digits := digits_remove base (Nat.dvd_refl (b^(h+1)))
    (by omega : b^(h+1) ≤ x t) (by omega)
  rw [WidePrice.digit_one base] at digits
  have upper := digits_power_bound base (by omega : x t-b^(h+1) < b^((h-2)/2))
  have time := digits_complement base _ t u
  have tail := digits_power_bound base late
  have gap := Nat.mul_le_mul_left (b-1) (by omega : (h-2)/2+(h-2)/2+2 ≤ h)
  rw [Nat.mul_add,Nat.mul_add] at gap
  have eq := path t l u
  unfold Chart.positive at eq
  omega

theorem finish (hb : 128 ≤ b) (hh : 16 ≤ h) (price : A ≤ ↑b)
    (order : lo ≤ b^h) (path : ExactPortion b A lo (b^h) x)
    (init : x lo ≤ b^(h+1)+(b-1)*(h+1)+A.toNat)
    (peak : ∀ t, lo ≤ t → t ≤ b^h → x t < b^(h+1)+b^((h-2)/2)) :
    x (b^h) ≤ b^(h+1)+(b-1)*(h+1)+A.toNat := by
  apply Nat.le_of_not_gt
  intro high
  let V := b^((h-2)/2)
  have back (n : Nat) (small : n ≤ V) (lt : lo+n ≤ b^h) :
      x (b^h)+n ≤ x (b^h-n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega) (by omega)
      have l : lo ≤ b^h-(n+1) := by omega
      have u : b^h-(n+1) < b^h := by omega
      have eq : b^h-(n+1)+1=b^h-n := by omega
      have dec := descent hb hh price path l u (by unfold V at small; omega)
        (peak _ l (Nat.le_of_lt u)) (by rw [eq]; omega)
      rw [eq] at dec
      omega
  by_cases short : b^h-lo ≤ V
  · have := back _ short (by omega)
    rw [Nat.sub_sub_self order] at this
    omega
  have := back V (Nat.le_refl _) (by omega)
  have := peak (b^h-V) (by omega) (by omega)
  unfold V at *
  omega

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

theorem local_cap (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (hh : 16 ≤ h) (hq : q < r.b) (price : A ≤ ↑r.b)
    (cheap : A+1-↑q ≤ localFloor D i-1) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x) (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo ≤ r.b^(h+1)+(r.b-1)*(h+1)+A.toNat)
    (early : ∀ t, lo ≤ t → t ≤ hi → t ≤ q*r.b^(h-1) → x t < r.b^(h+1)) :
    x hi < r.b^(h+1)+r.b^((h-2)/2) ∧
      (hi = r.b^h → x hi ≤ r.b^(h+1)+(r.b-1)*(h+1)+A.toNat) := by
  have peak (t : Nat) (l : lo ≤ t) (u : t ≤ hi) :=
    local_upper checked mem hb idx hh hq price cheap l (Nat.le_trans u stop)
      (path.restrict (Nat.le_refl _) u) ok (tag.restrict (Nat.le_refl _) u) init
      (fun j jl ju => early j jl (Nat.le_trans ju u))
  refine ⟨peak hi order (Nat.le_refl _),?_⟩
  rintro rfl
  exact finish hb hh price order path init peak

theorem cap (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (hh : 16 ≤ h) (hq : q < r.b) (price : A ≤ ↑r.b)
    (cheap : A+1-↑q ≤ D.floorMin-1) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x) (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo ≤ r.b^(h+1)+(r.b-1)*(h+1)+A.toNat)
    (early : ∀ t, lo ≤ t → t ≤ hi → t ≤ q*r.b^(h-1) → x t < r.b^(h+1)) :
    x hi < r.b^(h+1)+r.b^((h-2)/2) ∧
      (hi = r.b^h → x hi ≤ r.b^(h+1)+(r.b-1)*(h+1)+A.toNat) := by
  have := min_le_floor (Requests.record_covered mem) idx
  exact local_cap checked mem hb idx hh hq price (by omega) order stop path ok tag init early

end Classification.General.PreFloor

import Classification.General.PreFloorBound
import Classification.General.UnitCell

/-!
The excess over the power P=b^(h+1) has price at most the local
floor minus one after the clock prefix q*b^(h-1) is removed.
The small-order peak estimate applies at order h-2, leaving room
for a strict descent at the end of the original clock.
-/
namespace Classification.General.PreFloor
open Matched GroupTiming

def Early (r : Obstruction.Row) (i q : Nat) (A : Int) :=
  ∀ h ≥ 16, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    lo ≤ hi → hi ≤ r.b^h → x lo+9*r.b ≤ r.b^h →
    ExactPortion r.b A lo hi x → Group r i p → PortionPhase r.b A lo hi x p →
    ∀ t, lo ≤ t → t ≤ hi → t ≤ q*r.b^(h-1) → x t < r.b^(h+1)

variable {b h q t : Nat} {A : Int}

theorem room (hb : 128 ≤ b) (hh : 16 ≤ h) (price : A ≤ ↑b) :
    (b-1)*(h+1)+A.toNat ≤ b*(b+(h-2))^4 ∧
    (b-1)*(h+1)+A.toNat+9*b < b^((h-2)/2) := by
  have pay : (b-1)*(h+1)+A.toNat ≤ b*(h+2) := by
    have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
    rw [Nat.mul_succ b (h+1)]
    omega
  constructor
  · refine Nat.le_trans pay (Nat.mul_le_mul_left _ ?_)
    have := Nat.pow_le_pow_right (by omega : 0 < b+(h-2)) (by decide : 1 ≤ 4)
    rw [Nat.pow_one] at this
    omega
  let e := (h-2)/2
  have wide : 7 ≤ e := by unfold e; omega
  have scale := pow_grows (by omega : 2 ≤ b) (e-2)
  have up := Nat.mul_le_mul_right (e-2) hb
  have step := Nat.mul_lt_mul_of_pos_left scale (by omega : 0 < b)
  rw [← Nat.pow_succ',show (e-2).succ=e-1 by omega] at step
  have fit : h+2+9 < b^(e-1) := by unfold e at *; omega
  have le := Nat.mul_lt_mul_of_pos_left fit (by omega : 0 < b)
  rw [Nat.mul_add b (h+2) 9,← Nat.pow_succ',show (e-1).succ=e by omega,
    Nat.mul_comm b 9] at le
  unfold e at le
  omega

theorem clock_split (hb : 2 ≤ b) (hh : 1 ≤ h) (hq : q < b)
    (l : q*b^(h-1) ≤ t) (u : t < b^h) :
    digits b t = digits b (q*b^(h-1))+digits b (t-q*b^(h-1)) := by
  have := digits_top (q:=q) (t:=t-q*b^(h-1)) hb hh (by rw [Nat.add_sub_of_le l]; exact u)
  rw [Nat.add_sub_of_le l] at this
  rwa [digits_shift hb,digits_small hb q hq]

variable {r : Obstruction.Row} {D : Requests.Data} {i lo hi : Nat} {p : Int} {x : Nat → Nat}

theorem local_upper (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (hh : 16 ≤ h) (hq : q < r.b) (price : A ≤ ↑r.b)
    (cheap : A+1-↑q ≤ localFloor D i-1) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x) (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo ≤ r.b^(h+1)+(r.b-1)*(h+1)+A.toNat)
    (early : ∀ t, lo ≤ t → t ≤ hi → t ≤ q*r.b^(h-1) → x t < r.b^(h+1)) :
    x hi < r.b^(h+1)+r.b^((h-2)/2) := by
  have base : 2 ≤ r.b := by omega
  have hr := (List.of_mem_zip mem).1
  obtain ⟨budget,small⟩ := room hb hh price
  have width := Nat.pow_le_pow_right (by omega : 0 < r.b) (by omega : (h-2)/2 ≤ h+1)
  let P := r.b^(h+1)
  let T := q*r.b^(h-1)
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,l,u,high,under⟩ := WidePrice.crossing order
    (by omega : x lo < r.b^(h+1)+r.b^((h-2)/2)) hit
  obtain ⟨j,lj,uj,bound,above⟩ := UnitTurn.last_entry (Nat.le_of_lt l)
    (by unfold P; omega : x lo ≤ P+((r.b-1)*(h+1)+A.toNat))
    (fun t lt ut below => by
      have := path.growth base lt (Nat.lt_of_lt_of_le ut u) (by exact below : x t < r.b^(h+1))
      unfold P at *; omega)
    (by unfold P; omega)
  have left : T ≤ j := by
    apply Nat.le_of_not_gt
    intro before
    have := early j lj (Nat.le_trans uj u) (Nat.le_of_lt before)
    have := above j (Nat.le_refl _) uj
    unfold P at *
    omega
  have right := Nat.le_trans left uj
  obtain ⟨seg,phase⟩ := WidePrice.strip base (path.restrict lj u) (tag.restrict lj u)
    left right above
    (fun t lt ut => clock_split base (by omega) hq (Nat.le_trans left lt) (by omega))
    (fun t lt ut => digits_remove base (Nat.dvd_refl P)
      (above t lt (Nat.le_of_lt ut)) (by
        have := under t (by omega) ut
        unfold P; omega))
  have adjust : coefficient r.b A T P = A+1-↑q := by
    unfold coefficient T P
    rw [WidePrice.digit_one base,digits_shift base,digits_small base _ hq]
    rfl
  rw [adjust] at seg phase
  have rotated := rotates_group hr (by omega : 8 ≤ h-1) i T (Nat.dvd_mul_left _ _) p ok
  have start : drop T P x (j-T) ≤ r.b*(r.b+(h-2))^4 := by
    rw [drop_eval _ _ left]
    omega
  have endpt := local_bound checked mem hb idx (by omega : 14 ≤ h-2) cheap
    (Nat.sub_le_sub_right uj _) seg rotated phase start
  rw [drop_eval _ _ right] at endpt
  unfold P at endpt
  omega

end Classification.General.PreFloor

import Classification.General.PeakBatch

/-!
The two estimates from the same checked four-digit words overlap
at height 96. Small starts use the direct bounded-start certificate,
and the coarse constant 2*b^21 suffices above this overlap.
-/
namespace Classification.General.PreFloor

open Matched GroupTiming

variable {b h z : Nat} {r : Obstruction.Row} {D : Requests.Data}
  {i lo hi : Nat} {c p : Int} {x : Nat → Nat}

theorem short (hb : 128 ≤ b) (small : h < 96) : b*(b+h)^4 ≤ b^6/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ ≤ b*(2*b)^4*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : b+h ≤ 2*b) _))
    _ = 64*b^5 := by
      rw [Nat.mul_pow,Nat.pow_succ' (n:=4),show (64:Nat)=2^4*4 by decide]
      ac_rfl
    _ ≤ b*b^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (Nat.pow_succ' (n:=5)).symm

theorem digits_fit (hb : 128 ≤ b) (large : 96 ≤ h) : b+h ≤ b^(h/16) := by
  let j := h/16
  have enough : 6 ≤ j := by unfold j; omega
  have power := pow_grows (by omega : 2 ≤ b) (j-1)
  have left := Nat.mul_le_mul_right (j-1) hb
  rw [Nat.mul_sub b j 1,Nat.mul_one] at left
  have base : b+h ≤ b*j := by unfold j at *; omega
  have right := Nat.mul_le_mul_left b (by omega : j ≤ b^(j-1))
  rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)] at right
  exact Nat.le_trans base right

theorem long (hb : 128 ≤ b) (large : 96 ≤ h) (init : z ≤ b*(b+h)^4) :
    2*b^21*(z+1) < b^(h/2) := by
  let n := 1+h/16*4
  have le := Nat.le_trans init (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (digits_fit hb large) 4))
  rw [← Nat.pow_mul,← Nat.pow_succ',Nat.succ_eq_add_one,Nat.add_comm _ 1] at le
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have fit : z+1 ≤ 2*b^n := by unfold n at *; omega
  calc
    _ ≤ 2*b^21*(2*b^n) := Nat.mul_le_mul_left _ fit
    _ = 4*b^(21+n) := by rw [Nat.pow_add b 21 n,show (4:Nat)=2*2 by decide]; ac_rfl
    _ < b*b^(21+n) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = b^(21+n+1) := (Nat.pow_succ' (n:=21+n)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold n; omega)

theorem from_detail (data : PeakBatch.Detail r D i) (hr : r ∈ Obstruction.rows)
    (hb : 128 ≤ r.b) (depth : 14 ≤ h) (cost : c ≤ localFloor D i-1)
    (order : lo ≤ hi) (path : ExactPortion r.b c lo hi x)
    (ok : Group r i p) (tag : PortionPhase r.b c lo hi x p)
    (init : x lo ≤ r.b*(r.b+h)^4) : x hi < r.b^(h/2) := by
  by_cases small : h < 96
  · have bound := data.small cost order path ok tag (Nat.le_trans init (short hb small))
    have enough : 2*r.b^6 ≤ r.b^7 := by
      rw [Nat.pow_succ' (n:=6)]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le bound (Nat.le_trans enough
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have linear : LinearPeak r.b (localFloor D i) (2*r.b^21) (Group r i) :=
    linear_of_top hr data.high
  exact Nat.lt_of_le_of_lt (linear cost order path ok tag) (long hb (by omega) init)

theorem local_bound (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (depth : 14 ≤ h) (cost : c ≤ localFloor D i-1) (order : lo ≤ hi)
    (path : ExactPortion r.b c lo hi x) (ok : Group r i p) (tag : PortionPhase r.b c lo hi x p)
    (init : x lo ≤ r.b*(r.b+h)^4) : x hi < r.b^(h/2) := by
  have hr := (List.of_mem_zip mem).1
  exact from_detail (PeakBatch.details PeakBatch.roster checked hr mem i idx)
    hr hb depth cost order path ok tag init

theorem bound (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (depth : 14 ≤ h) (cost : c ≤ D.floorMin-1) (order : lo ≤ hi)
    (path : ExactPortion r.b c lo hi x) (ok : Group r i p) (tag : PortionPhase r.b c lo hi x p)
    (init : x lo ≤ r.b*(r.b+h)^4) : x hi < r.b^(h/2) := by
  have := min_le_floor (Requests.record_covered mem) idx
  exact local_bound checked mem hb idx depth (by omega) order path ok tag init

end Classification.General.PreFloor

import Classification.General.PreNextCell

/-! The signed allowance propagates across the entire parent.
For any single cut the record is strictly later than the preceding
cut. In particular the last two records belong to positive portions. -/
namespace Classification.General.PreNext
open PreTerminal (Event)

variable {b k a i q T W t : Nat} {allow : Int → Prop} {p : Int}
    {x : Nat → Int} {c : PreTerminal.Mark}

theorem end_eq (b k q : Nat) (x : Nat → Int) :
    piece b k q x (b^k)-↑(b^(k+1):Nat)=piece b k (q+1) x 0 := by
  rw [piece,piece,Nat.succ_mul q (b^k),Nat.succ_mul q (b^(k+1))]
  simp only [Nat.add_zero]
  omega

theorem at_end (b k q : Nat) (x : Nat → Int) :
    piece b k q x (b^k)-↑(b^(k+1):Nat)=x ((q+1)*b^k)-↑((q+1)*b^(k+1):Nat) := by
  rw [end_eq,piece,Nat.add_zero]

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem grid (run : Launch b a (k+1) p x) (ok : allow p) (hq : q ≤ b) :
    Start b k q x ∧ ∀ j ≤ q*b^k, x j < ↑((q+1)*b^(k+1):Nat) := by
  have size := s.sizes
  induction q with
  | zero =>
    have init := run.high
    have pos := run.low
    have := s.next_entry
    constructor
    · constructor
      · simpa only [origin,if_pos rfl,piece,Nat.zero_mul,Nat.add_zero,
          Int.ofNat_zero,Int.sub_zero] using pos
      simpa only [piece,Nat.zero_mul,Nat.add_zero,Int.ofNat_zero,Int.sub_zero,
        if_pos rfl] using init
    intro j le
    rw [Nat.zero_mul] at le
    rw [show j=0 by omega,Nat.one_mul]
    omega
  | succ q ih =>
    obtain ⟨start,early⟩ := ih (by omega)
    have cell := s.cell run ok (by omega) start
    have after := cell.low
    rw [end_eq] at after
    have upper := cell.cap (b^k) (Nat.le_refl _)
    have eq := end_eq b k q x
    constructor
    · constructor
      · rw [origin,if_neg (by omega : q+1 ≠ 0)]
        exact after
      rw [if_neg (by omega : q+1 ≠ 0)]
      omega
    intro j le
    rw [Nat.succ_mul q] at le
    rw [Nat.succ_mul (q+1)]
    by_cases before : j ≤ q*b^k
    · have := early j before
      omega
    have := cell.cap (j-q*b^k) (by omega)
    rw [piece,Nat.add_sub_of_le (by omega : q*b^k ≤ j)] at this
    rw [Nat.succ_mul q (b^(k+1))]
    omega

theorem full (run : Launch b a (k+1) p x) (ok : allow p)
    (hq : q < b) : Cell b k q x :=
  s.cell run ok hq (s.grid run ok (Nat.le_of_lt hq)).1

theorem live (run : Launch b a (k+1) p x) (ok : allow p)
    (pos : 1 ≤ q) (hq : q < b) (left : q*b^k ≤ i) (right : i ≤ (q+1)*b^k) :
    0 ≤ x i := by
  rw [Nat.succ_mul] at right
  have safe := (s.full run ok hq).safe (i-q*b^k) (by omega)
  rw [piece,Nat.add_sub_of_le left] at safe
  have := Nat.le_mul_of_pos_left (b^(k+1)) pos
  omega

theorem last_cell (run : Launch b a (k+1) p x) (ok : allow p) (hq : q < b)
    (event : Event ((q+1)*b^k) ((q+1)*b^(k+1)) 0 t (nat x) c) :
    q*b^k < t ∧ t ≤ (q+1)*b^k ∧ ↑(q*b^(k+1):Nat) ≤ x t := by
  have hb := s.hb
  have size := s.sizes
  have large := Nat.pow_pos (n:=k) (by omega : 0 < b)
  have clock := event.clock
  have value := event.value
  unfold nat at value
  rcases event.kind with hit|miss
  · have lt : q*b^k < t := by
      apply Nat.lt_of_not_ge
      intro bad
      have := (s.grid run ok (Nat.le_of_lt hq)).2 t bad
      have pos := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (n:=k+1) (by omega : 0 < b))
      change 0 < (q+1)*b^(k+1) at pos
      omega
    rw [Nat.succ_mul] at value
    omega
  have eq : t=(q+1)*b^k := by omega
  have lower := (s.full run ok hq).low
  rw [at_end,← eq,Nat.succ_mul q (b^(k+1))] at lower
  rw [Nat.succ_mul] at clock ⊢
  omega

end Stage
end Classification.General.PreNext

import Classification.General.PreLong

/-! The full 0.30 terminal factor suffices in the long words.
Use the actual sums of the first-digit weights at the two cuts
instead of rounding every interval to its largest digit weight. -/
namespace Classification.General.PreLong

open Mass PreObserve

def coefficient (g i : Nat) : Int := (g:Int)+2-i
def budget (b i : Nat) := max 3 (i-1)+(3*b+9)/10
def delay (P i : Nat) := P+4-i
def limit (b i : Nat) := b-1-i
def goal (b i : Nat) := b-2-i

def test (b i : Nat) : Bool :=
  decide (before (z b) b (delay (3*b/5) i) + before (z b) b (4+budget b i) < G b)

def all (b : Nat) : Bool := (List.range (3*b/5-2)).all (fun j => test b (j+1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked : (List.range 129).all (fun n => all (128+n)) = true := by
  decide +kernel

variable {b i P : Nat}

theorem price (hb : 128 ≤ b) (top : b ≤ 256) (hP : P ≤ 3*b/5)
    (hi : 1 ≤ i) (upper : i+2 ≤ P) :
    before (z b) b (delay P i) + before (z b) b (4+budget b i) < G b := by
  have row : all b = true := by
    obtain ⟨n,rfl⟩ := Nat.le.dest hb
    exact List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp row (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at ok
  unfold test at ok
  have room := of_decide_eq_true ok
  have := before_mono (valid hb)
    (by unfold delay; omega : delay P i ≤ delay (3*b/5) i) (by unfold delay; omega : delay (3*b/5) i ≤ b)
  omega

end Classification.General.PreLong

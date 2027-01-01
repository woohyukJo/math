import Classification.General.PreShort

/-!
The weak price gives the two timing cuts needed from (6). For the
strong comparison after the q = 6 reset we can use the existing
three-digit price of PreDelay, even with its larger allowed rate.
-/
namespace Classification.General.PreShort

open PreDelay

def clock54 (b : Nat) := 54*b/100
def clock78 (b : Nat) := 78*b/100
def row30 (b : Nat) := 4+(3*b+9)/10
def row07 (b : Nat) := (7*b+99)/100
def low07 (b : Nat) := 7*b/100

def strongCut (b : Nat) : Cut := ⟨b^2,b^3-1,true⟩

def prices (b : Nat) : Bool :=
  decide (12*clock54 b < 11*(b-(9+row30 b)) ∧
          12*clock78 b < 11*(b-(9+row07 b))) &&
  validStrong b &&
  segment b (clock54 b*b) ((b-low07 b+1)*b^2) (strongCut b)

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 2048 in
theorem checked : (List.range 129).all (fun i => prices (128+i)) = true := by
  decide +kernel

variable {b k g q u w K : Nat} {d : Int} {allow : Int → Prop}

theorem costs (hb : 128 ≤ b) (top : b ≤ 256) :
    12*clock54 b < 11*(b-(9+row30 b)) ∧ 12*clock78 b < 11*(b-(9+row07 b)) ∧
    validStrong b = true ∧ segment b (clock54 b*b) ((b-low07 b+1)*b^2) (strongCut b) = true := by
  obtain ⟨i,rfl⟩ := Nat.le.dest hb
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
  simp only [prices,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem Input.weak (src : Input b g K d allow) (hq : q ≤ 9)
    (hu : 0 < u) (gap : 12*u < 11*(b-(9+w))) :
    ∃ N, ∀ k ≥ N, PreObserve.Exclusion b ((g : Int)+q-9) allow 0 u (9+w) k := by
  have hb := src.base
  have cost := src.high
  have span := src.span
  have sq := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two b] at sq
  exact PreObserve.eventual hb hu (by omega) (by omega) (by omega) src.rot
    (PreObserve.line_bound hb (by omega : (g : Int)-d ≤ ↑b) (by omega) (by omega)
      src.peak src.speed)

theorem Input.strong (src : Input b g K d allow) :
    Step b ((g : Int)+6-↑(b-low07 b : Nat)) allow (clock54 b*b)
      ((b-low07 b+1)*b^2) (b^2) (b^3-1) := by
  have hb := src.base
  have cost := src.high
  obtain ⟨_,_,valid,seg⟩ := costs hb src.top
  let A := (g : Int)+6-↑(b-low07 b : Nat)
  have high : A+↑(bump b) ≤ ↑g := by unfold A bump H low07; omega
  have price := line_price hb src.span (by omega) src.peak src.speed valid high true
  rw [Int.add_sub_cancel] at price
  exact single (c := strongCut b) hb src.rot price seg

end Classification.General.PreShort

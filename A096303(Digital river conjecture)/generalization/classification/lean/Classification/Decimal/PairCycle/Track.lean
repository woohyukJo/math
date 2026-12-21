import Classification.Decimal.PairCycle.Exit

namespace Classification.Decimal.PairCycle
open Envelope

/-- The phase used here has the opposite sign to Envelope.phase. -/
def Stamp (p c d i x : Nat) :=
  (p=3 ∨ p=6) ∧ phase c d i x=(if i%2=0 then 9-p else p)

def Weak (p d : Nat) := p=3 ∨ (p=6 ∧ 1≤d)

def Bound (p c d N H V W : Nat) :=
  ∀ {i j x y}, j≤N → x≤H → Stamp p c d i x → Track c d i x j y →
    y≤V ∧ (j=N → y≤W)

def Block (p c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤i → j≤J+L → x≤B+H → Stamp p c d i x → Track c d i x j y →
    y≤B+V ∧ (j=J+L → y≤B+W)

variable {p c d i j x y : Nat}

theorem Stamp.step (g : Stamp p c d i x)
    (eq : phase c d (i+1) y=2*phase c d i x%9) : Stamp p c d (i+1) y := by
  obtain ⟨s,a⟩ := g
  refine ⟨s,?_⟩
  rw [eq,a]
  split <;> split <;> omega

theorem Stamp.last (g : Stamp p c d i x) (t : Track c d i x j y) : Stamp p c d j y := by
  induction t with
  | start => exact g
  | step _ _ eq ih => exact ih.step eq

theorem Stamp.tag (g : Stamp p c 0 i x) : Tag c p i x := by
  obtain ⟨a,b⟩ := g
  unfold Tag
  unfold phase at b
  split at b <;> split <;> omega

theorem ofTag (a : p=3 ∨ p=6) (g : Tag c p i x) : Stamp p c 0 i x := by
  unfold Tag at g
  refine ⟨a,?_⟩
  unfold phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle

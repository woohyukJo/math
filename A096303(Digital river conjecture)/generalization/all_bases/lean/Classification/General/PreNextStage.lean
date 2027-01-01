import Classification.General.PreNextGuard
import Classification.General.PreTower

/-! Uniform size conditions for the signed table. T and W are
the fixed upper bounds on lead and overshoot of an ordinary
strictly early first hit. -/
namespace Classification.General.PreNext
open Matched

def jump (b a k : Nat) := (b-1)*(k+3)+a
def budget (b a T W k : Nat) := W+(T+1)*jump b a k+3*((b-1)*(k+2))

structure Stage (b a : Nat) (allow : Int → Prop) (T W k : Nat) : Prop where
  base : 128 ≤ b
  long : 8 ≤ k
  width : budget b a T W k ≤ entry k
  rot : Rotates (b^k) allow
  stable : ∀ p, allow p → Projection.StableNonzero b p
  reverse : ∀ F ≥ (b-1)*(k+1), Reverse.Bounded b 0 F (F+F/2)
  window : PreInner.Window b (k+1) T W a
  lower : Lower b a allow (k+1)

variable {R₀ : Nat}
variable {b a T W k L i : Nat} {r : Obstruction.Row} {allow : Int → Prop}

private theorem widths (b a T W : Nat) :
    ∃ M, ∀ k ≥ M, budget b a T W k ≤ entry k := by
  let A := (T+1)*(b-1)+3*(b-1)
  let C := W+(T+1)*((b-1)*3+a)+3*((b-1)*2)
  have formula (k : Nat) : budget b a T W k=A*k+C := by
    unfold A C budget jump
    rw [Nat.add_mul ((T+1)*(b-1)) (3*(b-1)) k,Nat.mul_assoc (T+1) (b-1) k,Nat.mul_assoc 3 (b-1) k,
      Nat.mul_add (b-1) k 3,Nat.mul_add (b-1) k 2,
      Nat.add_assoc ((b-1)*k) ((b-1)*3),Nat.mul_add (T+1),Nat.mul_add 3]
    omega
  refine ⟨2*A+2*C+1,?_⟩
  intro k hk
  have first := Nat.mul_le_mul_right k (by omega : 2*A ≤ k)
  rw [Nat.mul_assoc] at first
  rw [formula,entry,Nat.succ_mul k (k+1),Nat.mul_succ k k]
  omega

theorem stages_of_tower (hr : PreTag.Tower r R₀) (hb : 128 ≤ r.b) (i : Nat)
    (upper : PreInner.Coarse r.b a)
    (lower : ∃ N, ∀ n ≥ N, Lower r.b a (Group r i) n) :
    ∃ T W N, ∀ k ≥ N, Stage r.b a (Group r i) T W k := by
  obtain ⟨T,W,I,window⟩ := upper.window (by omega)
  obtain ⟨J,contact⟩ := lower
  obtain ⟨L,reverse⟩ := Reverse.relative_bound (by omega : 2 ≤ r.b) 0 (by decide : 0 < 2)
  obtain ⟨M,fit⟩ := widths r.b a T W
  refine ⟨T,W,I+J+L+M+8+R₀,?_⟩
  intro k hk
  have enough := Nat.le_mul_of_pos_left (k+1) (by omega : 0 < r.b-1)
  exact ⟨hb,by omega,fit k (by omega),hr.rotates (by omega) i,
    fun _ ok => hr.nonzero ok,fun F le => reverse F (by omega),
    window (k+1) (by omega),contact (k+1) (by omega)⟩

theorem stages (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b) (i : Nat)
    (upper : PreInner.Coarse r.b a)
    (lower : ∃ N, ∀ n ≥ N, Lower r.b a (Group r i) n) :
    ∃ T W N, ∀ k ≥ N, Stage r.b a (Group r i) T W k :=
  stages_of_tower (PreTag.checked hr) hb i upper lower

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem hb : 2 ≤ b := Nat.le_trans (by decide) s.base

theorem square : (k+1)*(k+1) < b^(k+1) := by
  have := pow_grows (by decide : 2 ≤ 2) (k+1)
  have big := Nat.mul_lt_mul_of_lt_of_lt this this
  rw [← Nat.mul_pow] at big
  exact Nat.lt_of_lt_of_le big (Nat.pow_le_pow_left (by have := s.base; omega) _)

theorem next_entry : entry (k+1) ≤ (k+1)*(k+1) := by
  have := s.long
  have := Nat.le_mul_of_pos_left (k+1) (by omega : 0 < k+1)
  unfold entry
  rw [Nat.succ_mul (k+1) (k+1+1),Nat.mul_succ (k+1) (k+1)]
  have more := Nat.mul_le_mul_right (k+1) (by omega : 3 ≤ k+1)
  omega

theorem sizes :
    (b-1)*(k+1) ≤ (b-1)*(k+2) ∧ (b-1)*(k+2)+a ≤ jump b a k ∧
    3*((b-1)*(k+2)) ≤ entry k ∧ W+T*jump b a k+jump b a k ≤ entry k ∧
    entry k ≤ (k+1)*(k+1) ∧ (k+1)*(k+1) < b^(k+1) := by
  have eq : jump b a k=(b-1)*(k+2)+(b-1)+a := by
    rw [jump,Nat.mul_succ (b-1) (k+2)]
  have := Nat.mul_le_mul_left (b-1) (by omega : k+1 ≤ k+2)
  have bound := s.width
  rw [budget,Nat.succ_mul T] at bound
  have := s.square
  have ee : entry k ≤ (k+1)*(k+1) := Nat.div_le_self _ _
  omega

theorem room : 4*b ≤ entry k := by
  have := s.base
  have := s.long
  have := s.sizes
  have := Nat.mul_le_mul_left (b-1) (by omega : 10 ≤ k+2)
  omega

end Stage
end Classification.General.PreNext

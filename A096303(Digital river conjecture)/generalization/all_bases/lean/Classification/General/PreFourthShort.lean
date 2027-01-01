import Classification.General.PreFourthPair

/-!
For the shorter prefix choice in LastReset §2, use digit sum κ+2+d
and units digit three. This gives prices g+3, g+2, g+1, g. All four
words use only the original passage assumption at g.
-/
namespace Classification.General.PreFourth

open PreShort

variable {b g K l : Nat} {d : Int} {allow : Int → Prop}

def AtZero (b l g : Nat) (allow : Int → Prop) : Prop :=
  ∀ {L : Nat} {x y z : Nat → Nat}, Window b l L →
    Word b l g 3 L allow x → Word b l g 2 L allow y → Word b l g 1 L allow z →
    L ≤ 2*x 0 → x 0 ≤ pivot b l+bill b l → y 0 = x (b^l) → z 0 = y (b^l) →
    b^l ≤ 1000*z (b^l) ∧ 100*z (b^l) ≤ 3*b^l

theorem to_zero (src : Input b g K d allow) : ∃ N, ∀ l ≥ N, AtZero b l g allow := by
  obtain ⟨M,wide⟩ := rooms src.base K
  obtain ⟨A,pass⟩ := src.pass_high
  obtain ⟨B,terminal⟩ := terminals src
  obtain ⟨C,tail⟩ := last_pair src
  obtain ⟨D,force⟩ := src.force
  obtain ⟨E,oneHit⟩ := first_one src
  refine ⟨M+A+B+C+D+E+1,?_⟩
  rintro (_|k) hk
  · omega
  intro L x y z window first second third low high start next
  have room := wide (k+1) (by omega)
  have route := tail (k+1) (by omega)
  have launch := force (k+1) (by omega)
  have gcap := src.high
  have height := window.1
  have firstLow : 4*b^(k+1) ≤ 1000*x 0 := by omega
  have xEnd := first.retention room window gcap (by decide) high
    (Nat.le_refl 4) firstLow (Nat.le_refl _)
  have yLow : 3*b^(k+1) ≤ 1000*y 0 := by omega
  have yHigh : y 0 ≤ pivot b (k+1)+bill b (k+1) := by
    rw [start]
    exact first.bound room window gcap (by decide) high (Nat.le_refl _)
  have yEnd := second.retention room window gcap (by decide) yHigh
    (by decide : 3 ≤ 4) yLow (Nat.le_refl _)
  have zLow : 2*b^(k+1) ≤ 1000*z 0 := by omega
  have zHigh : z 0 ≤ pivot b (k+1)+bill b (k+1) := by
    rw [next]
    exact second.bound room window gcap (by decide) yHigh (Nat.le_refl _)
  have zEnd := third.retention room window gcap (by decide) zHigh
    (by decide : 2 ≤ 4) zLow (Nat.le_refl _)
  have init : Entry6 b (k+1) (y 0) := by
    rw [start]
    exact three src room (pass k (by omega)) (terminal k (by omega)) window first
      (launch 3 (by decide) (by decide)) high (by omega)
  have small : z 0 < low07 b*b^(k+1) := by
    rw [next]
    exact route.two src room window second (launch 2 (by decide) (by decide)) yHigh init (by omega)
  exact ⟨by omega,route.one src room window third (oneHit k (by omega) third)
    zHigh small⟩

def Short (b l g : Nat) (allow : Int → Prop) (xs : List Nat) : Prop :=
  ∀ {L : Nat} {x y z w : Nat → Nat}, Window b l L →
    Word b l g 3 L allow x → Word b l g 2 L allow y →
    Word b l g 1 L allow z → Word b l g 0 L allow w →
    L ≤ 2*x 0 → x 0 ≤ pivot b l+bill b l →
    y 0 = x (b^l) → z 0 = y (b^l) → w 0 = z (b^l) →
    w (watch b l) ∈ xs ∧ ∀ t ≤ watch b l, w t < pivot b l

/-- Boundedly many fourth outputs at 2(H/b)+1. The list is uniform
over the starting data, phases and even the short reset height. -/
theorem short (src : Input b g K d allow) :
    ∃ B N, ∀ l ≥ N, ∃ xs : List Nat, xs.length ≤ B ∧ Short b l g allow xs := by
  obtain ⟨B,N,list⟩ := zero_list src
  obtain ⟨M,tail⟩ := to_zero src
  refine ⟨B,N+M,?_⟩
  intro l hl
  obtain ⟨xs,bound,cover⟩ := list l (by omega)
  refine ⟨xs,bound,?_⟩
  intro L x y z w window first second third fourth low high one two three
  obtain ⟨minStart,maxStart⟩ := tail l (by omega) window first second third low high one two
  exact cover fourth (by omega) (by omega)

end Classification.General.PreFourth

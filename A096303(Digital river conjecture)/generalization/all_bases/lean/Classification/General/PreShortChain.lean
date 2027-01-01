import Classification.General.PreShortForce

/-! The three completed short words and the entry of the fourth.
Neither a separate retention input nor any speed estimate above g
is needed for this reduction. -/
namespace Classification.General.PreShort

variable {b g K l L : Nat} {d : Int} {allow : Int → Prop} {x y z : Nat → Nat}

def End (b l g : Nat) (allow : Int → Prop) : Prop :=
  ∀ {L : Nat} {x y z : Nat → Nat}, Window b l L →
    Word b l g 7 L allow x → Word b l g 6 L allow y → Word b l g 5 L allow z →
    L ≤ 2*x 0 → x 0 ≤ pivot b l+bill b l → y 0 = x (b^l) → z 0 = y (b^l) →
    b^l ≤ 1000*z (b^l) ∧ 100*z (b^l) ≤ 3*b^l

theorem Input.endpoint (src : Input b g K d allow) : ∃ N, ∀ l ≥ N, End b l g allow := by
  obtain ⟨M,wide⟩ := rooms src.base K
  obtain ⟨A,pass⟩ := src.pass_high
  obtain ⟨B,terminal⟩ := src.terminal
  obtain ⟨C,tail⟩ := src.tail
  obtain ⟨D,force⟩ := src.force
  refine ⟨M+A+B+C+D+1,?_⟩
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
    exact src.seven room (pass k (by omega)) (terminal k (by omega)) window first
      (launch 7 (by decide) (by decide)) high (by omega)
  have small : z 0 < low07 b*b^(k+1) := by
    rw [next]
    exact route.six src room window second (launch 6 (by decide) (by decide)) yHigh init (by omega)
  exact ⟨by omega,route.five src room window third (launch 5 (by decide) (by decide))
    zHigh small (by omega)⟩

/-- The fourth word has no reset through the second observation.
It can therefore be handed to an ordinary record estimate. -/
theorem Input.four (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, ∀ {L : Nat} {x : Nat → Nat}, Word b l g 4 L allow x →
      100*x 0 ≤ 3*b^l →
      BeforeTop b (↑g+4) (pivot b l) 0 (2*b^(l-1)+1) x ∧
      ∃ p, allow p ∧ PortionPhase b (↑g+4) 0 (2*b^(l-1)+1) x p := by
  have hb := src.base
  have cost := (costs hb src.top).2.1
  obtain ⟨N,exclude⟩ := src.exclude (by decide : 4 ≤ 9)
    (by unfold clock78; omega : 0 < clock78 b) cost
  obtain ⟨M,wide⟩ := rooms hb K
  refine ⟨M+N,?_⟩
  intro l hl L x word small
  have room := wide l (by omega)
  have fit := room.space
  have cap := room.budget
  have lim : b^l ≤ row07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold row07; omega)
  have big := Nat.mul_le_mul_right (b^(l-1)) hb
  rw [room.units] at big
  have pos := Nat.pow_pos (by omega : 0 < b) (n := l-1)
  have upper := Nat.mul_le_mul_right (b^(l-1)) (by unfold clock78; omega : 3 ≤ clock78 b)
  have below (t : Nat) (lo : 0 ≤ t) (hi : t < 2*b^(l-1)+1) : x t < pivot b l :=
    Exclude.until (exclude l (by omega)) word (Nat.le_refl _)
      (by change x 0 < pivot b l; omega) (by omega) (by rw [Nat.zero_mul]; omega)
      lo (by omega) (by omega)
  obtain ⟨p,ok,phase⟩ := word.phase
  exact ⟨⟨word.ordinary (by omega) below,below⟩,p,ok,phase.restrict (Nat.le_refl _) (by omega)⟩

end Classification.General.PreShort

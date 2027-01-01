import Classification.General.PreShortLate

/-! The q = 6 and q = 5 words. An initial hit at q = 6 is a
separate case because it triggers an immediate reset. -/
namespace Classification.General.PreShort

variable {b l g q K m u v w s t L : Nat} {d : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem Exclude.until (out : Exclude b l g q allow m w u v)
    (word : Word b l g q L allow x) (cap : m ≤ b-9)
    (low : x s < m*b^l) (init : x s ≤ w*b^l) (start : u*b^(l-1) ≤ s)
    (order : s ≤ t) (final : t ≤ b^l) (limit : t ≤ v*b^(l-1)) :
    x t < m*b^l := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨j,hj,hj',atj,under⟩ := WidePrice.crossing order low hit
  have size : m*b^l ≤ pivot b l := Nat.mul_le_mul_right _ cap
  have seg := word.ordinary (by omega : j ≤ b^l)
    (fun i hl hu => Nat.lt_of_lt_of_le (under i hl hu) size)
  obtain ⟨p,ok,phase⟩ := word.phase
  exact Nat.not_le_of_gt (out hj start (by omega) (by omega) init ⟨seg,under⟩ ok
    (phase.restrict (Nat.zero_le _) (by omega))) atj

structure Tail (b l g : Nat) (allow : Int → Prop) : Prop where
  first6 : Exclude b l g 6 allow (b-9) (row30 b) 0 (clock54 b)
  reset6 : Exclude b l g 6 allow (b-9) (row07 b) 0 (clock78 b)
  end6 : Exclude b l g 6 allow (low07 b) 1 (clock54 b) b
  first5 : Exclude b l g 5 allow (b-9) (row07 b) 0 (clock78 b)

theorem Input.tail (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, Tail b l g allow := by
  have hb := src.base
  obtain ⟨left,right,_⟩ := costs hb src.top
  have early : 0 < clock54 b := by unfold clock54; omega
  have late : 0 < clock78 b := by unfold clock78; omega
  obtain ⟨A,a⟩ := src.exclude (by decide : 6 ≤ 9) early left
  obtain ⟨B,b'⟩ := src.exclude (by decide : 6 ≤ 9) late right
  obtain ⟨C,c⟩ := src.after6
  obtain ⟨D,d'⟩ := src.exclude (by decide : 5 ≤ 9) late right
  exact ⟨A+B+C+D,fun l hl => ⟨a l (by omega),b' l (by omega),c l (by omega),d' l (by omega)⟩⟩

/-- First alternative at q = 7, or an output exactly at a hit. -/
def Entry6 (b l y : Nat) : Prop := y ≤ row30 b*b^l ∨ pivot b l ≤ y

theorem Tail.six (tail : Tail b l g allow) (src : Input b g K d allow)
    (room : Room b l K) (window : Window b l L)
    (word : Word b l g 6 L allow x) (force : Force b l g 6 allow)
    (init : x 0 ≤ pivot b l+bill b l) (ready : Entry6 b l (x 0))
    (low : b^l ≤ 1000*x 0) : x (b^l) < low07 b*b^l := by
  have hb := room.base
  have cap := room.budget
  have large := room.space
  have pos : b^l ≤ low07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold low07; omega)
  by_cases hit : pivot b l ≤ x 0
  · have reset := word.reset room window src.high (by decide) init (by omega) hit
    rw [Nat.zero_add] at reset
    have small := window.1
    have after : b^l ≤ 1000*x 1 := by omega
    obtain ⟨t,ht,ht',reached⟩ := word.hit force (Nat.le_refl 1) after
    have lim : b^l ≤ row07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold row07; omega)
    have late : clock78 b*b^(l-1) < t := by
      apply Nat.lt_of_not_ge
      intro e
      have := Exclude.until tail.reset6 word (Nat.le_refl _) (by change x 1 < pivot b l; omega)
        (by omega) (by rw [Nat.zero_mul]; omega) ht (by omega) e
      exact Nat.not_le_of_gt this reached
    have fresh := word.reset room window src.high (by decide) init ht' reached
    have := src.late room word window (by decide) (by omega : clock78 b*b^(l-1) ≤ t+1)
      ht' fresh.2.1
    omega
  have h₀ := Or.resolve_right ready hit
  obtain ⟨t,ht,ht',reached⟩ := word.hit force (Nat.zero_le _) low
  have late : clock54 b*b^(l-1) < t := by
    apply Nat.lt_of_not_ge
    intro e
    have := Exclude.until tail.first6 word (Nat.le_refl _) (Nat.lt_of_not_ge hit) h₀
      (by rw [Nat.zero_mul]; omega) ht (by omega) e
    exact Nat.not_le_of_gt this reached
  have fresh := word.reset room window src.high (by decide) init ht' reached
  exact Exclude.until tail.end6 word (by unfold low07; omega) (by omega : x (t+1) < low07 b*b^l)
    (by rw [Nat.one_mul]; omega) (by omega) ht' (Nat.le_refl _) (Nat.le_of_eq room.units.symm)

theorem Tail.five (tail : Tail b l g allow) (src : Input b g K d allow)
    (room : Room b l K) (window : Window b l L)
    (word : Word b l g 5 L allow x) (force : Force b l g 5 allow)
    (init : x 0 ≤ pivot b l+bill b l) (ready : x 0 < low07 b*b^l)
    (low : b^l ≤ 1000*x 0) : 100*x (b^l) ≤ 3*b^l := by
  have hb := room.base
  have fit : low07 b*b^l ≤ pivot b l :=
    Nat.mul_le_mul_right _ (by unfold low07; omega : low07 b ≤ b-9)
  have cap : low07 b*b^l ≤ row07 b*b^l := Nat.mul_le_mul_right _ (by unfold low07 row07; omega)
  obtain ⟨t,ht,ht',reached⟩ := word.hit force (Nat.zero_le _) low
  have late : clock78 b*b^(l-1) < t := by
    apply Nat.lt_of_not_ge
    intro e
    have := Exclude.until tail.first5 word (Nat.le_refl _) (Nat.lt_of_lt_of_le ready fit) (by omega)
      (by rw [Nat.zero_mul]; omega) ht (by omega) e
    exact Nat.not_le_of_gt this reached
  have fresh := word.reset room window src.high (by decide) init ht' reached
  exact src.late room word window (by decide) (by omega : clock78 b*b^(l-1) ≤ t+1)
    ht' fresh.2.1

end Classification.General.PreShort

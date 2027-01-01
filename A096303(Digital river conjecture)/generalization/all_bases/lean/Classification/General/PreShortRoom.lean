import Classification.General.PreShortMass
import Classification.General.ReverseChart

/-! Space for short-word entries and resets. In particular every
reset is between half the reset height and one twentieth of the
word length. -/
namespace Classification.General.PreShort

open Reverse

def bill (b l : Nat) := 2*((b-1)*l)

structure Room (b l K : Nat) : Prop where
  base : 128 ≤ b
  long : 10 ≤ l
  entry : 1000*((K+1)*(2*bill b l+1)) ≤ b^l
  reverse : ∀ F ≥ b^l, Bounded b 0 F (F+F/(1000*b))

def Window (b l L : Nat) := b^l ≤ 100*L ∧ 100*L ≤ 2*b^l

variable {b l g q L K t : Nat} {allow : Int → Prop} {x : Nat → Nat}

theorem rooms (hb : 128 ≤ b) (K : Nat) : ∃ N, ∀ l ≥ N, Room b l K := by
  obtain ⟨M,cost⟩ := affine_pow (by omega : 2 ≤ b)
    (1000*((K+1)*(2*(2*(b-1))))) (1000*(K+1))
  obtain ⟨J,rev⟩ := Reverse.relative_bound (by omega : 2 ≤ b) 0 (by omega : 0 < 1000*b)
  refine ⟨M+J+10,?_⟩
  intro l hl
  have size := pow_grows (by omega : 2 ≤ b) l
  refine ⟨hb,by omega,?_,?_⟩
  · rw [bill,Nat.mul_add (K+1),Nat.mul_one,Nat.mul_add 1000,← Nat.mul_assoc 2 (b-1),
      ← Nat.mul_assoc 2 (2*(b-1)),← Nat.mul_assoc (K+1),← Nat.mul_assoc]
    exact Nat.le_of_lt (cost _ (by omega))
  intro F hF
  exact rev F (by omega)

theorem Room.budget (room : Room b l K) :
    1000 ≤ b^l ∧ 1000*(2*bill b l) ≤ b^l ∧ 1000*(K*(2*bill b l)) ≤ b^l := by
  have := room.entry
  rw [Nat.succ_mul (n := K),Nat.mul_succ K] at this
  omega

theorem Room.space (room : Room b l K) :
    2*b^l ≤ pivot b l ∧ pivot b l+bill b l < b^(l+1) := by
  have hb := room.base
  have := room.budget
  have high := Nat.mul_le_mul_right (b^l) hb
  unfold pivot
  rw [Nat.pow_succ',Nat.sub_mul,Nat.mul_comm 9]
  rw [Nat.mul_comm _ 9]
  omega

theorem Room.growth (room : Room b l K) (hg : g ≤ (b+1)/2+3) (hq : q ≤ 9) :
    (b-1)*(l+1)+g+q ≤ bill b l := by
  have hb := room.base
  have := Nat.mul_le_mul_left (b-1) room.long
  unfold bill
  rw [Nat.mul_succ]
  omega

theorem Word.bound (word : Word b l g q L allow x) (room : Room b l K)
    (window : Window b l L) (hg : g ≤ (b+1)/2+3) (hq : q ≤ 9)
    (init : x 0 ≤ pivot b l+bill b l) (ht : t ≤ b^l) :
    x t ≤ pivot b l+bill b l := by
  have hb := room.base
  have size := room.space
  have grow := room.growth hg hq
  have margin := room.budget
  have cap := window.2
  induction t with
  | zero => exact init
  | succ t ih =>
    have last := ih (by omega)
    have step := word.move t ht
    unfold PreShort.step at step
    split at step
    · have := digits_power_bound (by omega : 2 ≤ b) (by omega : x t < b^(l+1))
      rw [Chart.positive] at step
      omega
    have := digits_power_bound (by omega : 2 ≤ b) (by omega : x t-pivot b l < b^(l+1))
    rw [Chart.positive] at step
    omega

theorem Word.reset (word : Word b l g q L allow x) (room : Room b l K)
    (window : Window b l L) (hg : g ≤ (b+1)/2+3) (hq : q ≤ 9)
    (init : x 0 ≤ pivot b l+bill b l) (ht : t < b^l) (hit : pivot b l ≤ x t) :
    L ≤ 2*x (t+1) ∧ x (t+1) ≤ L+2*bill b l ∧ 20*x (t+1) ≤ b^l := by
  have hb := room.base
  have window' := window.1
  have cap := window.2
  have small := room.budget
  have last := word.bound room window hg hq init (Nat.le_of_lt ht)
  have size := room.space
  have grow := room.growth hg hq
  have step := word.move t ht
  rw [PreShort.step,if_neg (by omega),Chart.positive] at step
  have digit := digits_power_bound (by omega : 2 ≤ b) (by omega : x t-pivot b l < b^(l+1))
  have dec := digits_power_bound (by omega : 2 ≤ b) ht
  rw [Nat.mul_succ] at grow digit
  omega

/-- Complement both position and clock. Starting or resetting above
u costs less than one thousandth of a word in every negative excursion. -/
theorem Word.drop_limit (word : Word b l g q L allow x) (room : Room b l K)
    (window : Window b l L) (hg : g ≤ (b+1)/2+3) (hq : q ≤ 9)
    (init : x 0 ≤ pivot b l+bill b l) {u : Nat} (hu : u ≤ x 0)
    (base : 2*u ≤ L) (ht : t ≤ b^l) :
    1000*u ≤ 1000*x t + b^l := by
  have hb := room.base
  have hb' : 2 ≤ b := by omega
  have cap := window.2
  have space := room.space
  let F := b^(l+1)-u
  let y := fun j => b^(l+1)-1-x j
  have big : b^l ≤ F := by unfold F; omega
  have prev : Reverse.Reach b 0 F (b^l-t) (y t) := by
    induction t with
    | zero =>
      apply Reverse.Reach.start
      unfold y F
      omega
    | succ j ih =>
      have now := ih (by omega)
      rw [show b^l-j=b^l-(j+1)+1 by omega] at now
      apply now.step
      by_cases hit : pivot b l ≤ x j
      · have := (word.reset room window hg hq init ht hit).1
        left
        unfold y F
        omega
      have move := word.move j ht
      rw [PreShort.step,if_pos (by omega),Chart.positive] at move
      have next := word.bound room window hg hq init ht
      have clock := digits_complement hb' l j ht
      rw [show b^l-1-j=b^l-(j+1) by omega] at clock
      have digit := digits_complement hb' (l+1) (x j) (by omega)
      rw [Nat.mul_succ] at digit
      right
      unfold y
      omega
  have bounded := prev.bound (room.reverse F big)
  have fee : 1000*(F/(1000*b)) ≤ b^l := by
    have le := Nat.mul_div_le F (1000*b)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [← Nat.mul_assoc,Nat.mul_comm b 1000, ← Nat.pow_succ']
    exact Nat.le_trans le (Nat.sub_le _ _)
  unfold y F at *
  omega

theorem Word.retention (word : Word b l g q L allow x) (room : Room b l K)
    (window : Window b l L) (hg : g ≤ (b+1)/2+3) (hq : q ≤ 9)
    (init : x 0 ≤ pivot b l+bill b l) {a : Nat} (ha : a ≤ 4)
    (first : a*b^l ≤ 1000*x 0) (ht : t ≤ b^l) :
    a*b^l ≤ 1000*x t + b^l := by
  have low := window.1
  have margin := room.budget
  have upper := Nat.mul_le_mul_right (b^l) ha
  have bound := word.drop_limit room window hg hq init
    (Nat.min_le_left (x 0) (L/2)) (by omega) ht
  omega

end Classification.General.PreShort

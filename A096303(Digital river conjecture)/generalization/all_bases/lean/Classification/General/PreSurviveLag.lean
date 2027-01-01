import Classification.General.PreSurviveReverse

/-!
During a recovery the loss in height is at most a constant times
the carry order. The carry order is bounded by the number of clock
digits because the trial starts no earlier than b^(k-1).
-/
namespace Classification.General.PreSurvive

open WideRecover

def slack (b n : Nat) :=
  WideTrack.clock b+(b^3+2)*((b-1)*n)+20*b*Recover.radius b n

def Safe (b j : Nat) (v : Int) : Prop :=
  0 ≤ v ∧ ∀ n, j < b^n → (j:Int) ≤ v+↑(slack b n : Nat)

variable {b k t Y j : Nat} {g : Int} {x : Nat → Int}

section
variable (h : Trial b k Y t g x)
include h

theorem before (l : t ≤ j) (u : j ≤ Y) :
    (Y:Int) ≤ x j+↑((b^3+2)*((b-1)*k) : Nat) := by
  by_cases above : (Y:Int) ≤ x j
  · omega
  have start : gap Y x t < 0 := by unfold gap; have := h.above; omega
  have now : 0 ≤ gap Y x j := by unfold gap; omega
  have late := h.late
  obtain ⟨q,lq,uq,prev,live⟩ := Recover.last_run (by
    by_cases eq : t=j
    · subst j; omega
    omega : t < j) start now
  have small : (gap Y x j).toNat < (b^3+2)*((b-1)*k) := by
    apply prefix_height (f:=fun i => (gap Y x i).toNat) (lo:=q+1) (Y:=Y)
      h.base h.lower h.upper (wide_height h.base h.order)
      (h.entry lq (by omega) prev) uq u (by omega)
    intro i li ui
    rw [Int.toNat_of_nonneg (live (i+1) (by omega) ui)]
    rw [h.pre (by omega) (by omega) (live i li (by omega))]
    exact Int.le_refl _
  unfold gap at small
  omega

theorem after (l : Y ≤ j) (u : j ≤ Y+20*b) :
    x Y ≤ x j+↑(20*b*Recover.radius b k : Nat) := by
  have shift (i : Nat) (hi : i ≤ 20*b) :
      x Y ≤ x (Y+i)+↑(i*Recover.radius b k : Nat) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have start := h.before
      have near := h.near (by omega : t ≤ Y+i) (by omega)
      have := (h.move (by omega : t ≤ Y+i) (by omega) near.1 near.2).1
      have := ih (by omega)
      rw [← Nat.add_assoc,Nat.succ_mul]
      omega
  have le := Nat.mul_le_mul_right (Recover.radius b k) (by omega : j-Y ≤ 20*b)
  have := shift (j-Y) (by omega)
  rw [Nat.add_sub_of_le l] at this
  omega

theorem depth (l : t ≤ j) {n : Nat} (small : j < b^n) : k ≤ n := by
  have base := h.base
  have large := h.order
  have low := h.pivot.wide
  have start := h.late
  have mono := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le k 1)
  have enough := pow_grows (by omega : 2 ≤ b) (k-1)
  have le := Nat.mul_le_mul_left (b-1) (by omega : k ≤ b^(k-1))
  rw [Nat.sub_mul b 1 (b^(k-1)),Nat.one_mul,← Nat.pow_succ',show (k-1).succ=k by omega] at le
  apply Nat.le_of_not_gt
  intro short
  have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : n ≤ k-1)
  omega

theorem trial_safe (l : t ≤ j) (u : j ≤ Y+20*b) : Safe b j (x j) := by
  refine ⟨h.nonneg l u,?_⟩
  intro n small
  have high := depth h l small
  have first := Nat.mul_le_mul_left (b^3+2) (Nat.mul_le_mul_left (b-1) high)
  have last := Nat.mul_le_mul_left (20*b) (Nat.mul_le_mul_left (3*b) high)
  have base := h.base
  have room : 20*b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  unfold slack WideTrack.clock Recover.radius
  by_cases early : j ≤ Y
  · have := before h l early
    omega
  have := before h (Nat.le_of_lt h.before) (Nat.le_refl _)
  have gap := after h (by omega : Y ≤ j) u
  unfold Recover.radius at gap
  omega

end
end Classification.General.PreSurvive

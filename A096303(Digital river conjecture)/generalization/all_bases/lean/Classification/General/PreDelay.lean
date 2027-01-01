import Classification.General.PreDelayFollow

/-!
The fixed coefficient A may be any integer up to the speed-b floor.
Taking A=g yields FastDelay (3). The height is bounded strictly below
the integer floor of 3b/10 whole spatial cells.
-/
namespace Classification.General.PreDelay
open Matched LinePortion

variable {b L k lo hi : Nat} {A g d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem entry (hb : 128 ≤ b) (init : 10*x lo ≤ 3*b^(k+2)) :
    x lo < H b*b^(k+2) ∧
    bump b*b^(k+2)+x lo ≤ start b*b^k := by
  have pos : 0 < b^(k+2) := Nat.pow_pos (by omega)
  have large := Nat.le_mul_of_pos_left (b^(k+2)) (by unfold H; omega : 0 < H b)
  refine ⟨by omega,?_⟩
  rw [start,Nat.add_mul]
  rw [show b^(k+2)=b^2*b^k by rw [Nat.add_comm,Nat.pow_add],← Nat.mul_assoc]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
  have room := Nat.mul_le_mul_right (b^k)
    (by omega : 3*b^2 ≤ 10*((3*b^2+9)/10))
  rw [show b^(k+2)=b^2*b^k by rw [Nat.add_comm,Nat.pow_add],← Nat.mul_assoc] at init
  rw [← Nat.mul_assoc]
  exact Nat.le_trans init room

theorem below (hb : 128 ≤ b) (top : b ≤ 256)
    (span : 5*(g-d) ≤ 3*(b:Int)) (gcap : g ≤ ↑b)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c)
    (high : A ≤ g) :
    ∃ N, ∀ k ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
      b^k ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → 10*x lo ≤ 3*b^(k+1) →
      ExactPortion b A lo hi x → allow p → PortionPhase b A lo hi x p →
        x hi < H b*b^(k+1) := by
  obtain ⟨M,stop⟩ := stops hb top span gcap rot peak fast high
  refine ⟨M+1,?_⟩
  rintro (_|k) hk
  · omega
  intro lo hi x p beginAt order finish init seg ok tag
  obtain ⟨low,small⟩ := entry (k:=k) hb init
  let Y := bump b*b^(k+2)
  have full : Y + H b*b^(k+2) = b^(3+k) := by
    unfold Y bump
    rw [← Nat.add_mul, Nat.sub_add_cancel (by unfold H; omega : H b ≤ b),
      ← Nat.pow_succ',show (k+2).succ=3+k by omega]
  have endtime : hi ≤ b^2*b^k := by
    rw [← Nat.pow_add, Nat.add_comm 2 k]
    exact finish
  have cap : hi ≤ b^(3+k) := by
    exact Nat.le_trans finish (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨t,l,u,reached,under⟩ := WidePrice.crossing order low hit
  have same : b^(3+k) = b^(k+2+1) := by rw [show 3+k=k+2+1 by omega]
  have safe (j : Nat) (lj : lo ≤ j) (uj : j < t) : Y+x j < b^(3+k) := by
    have := under j lj uj
    omega
  obtain ⟨path,phase⟩ := WidePrice.add_head (k:=k+2) (by omega : 2 ≤ b)
    (seg.restrict (Nat.le_refl _) u) (tag.restrict (Nat.le_refl _) u)
    (fun j lj uj => by rw [← same]; exact safe j lj uj) (bump b)
    (show Y=bump b*b^(k+2) from rfl) (by unfold bump H; omega)
  have trial : PortionHit b (A-↑(bump b)) (b^(3+k)) lo t (fun j => Y+x j)
      (b^(3+k)-t) (Y+x t-b^(3+k)) :=
    ⟨l,path,safe,by omega,by omega⟩
  apply stop k (by omega) trial ok phase _ (by omega)
  rw [record,trial.record_start (by rw [← Nat.pow_succ'];exact beginAt)]
  exact small

theorem bound (hb : 128 ≤ b) (top : b ≤ 256)
    (span : 5*(g-d) ≤ 3*(b:Int)) (gcap : g ≤ ↑b)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c) :
    ∃ N, ∀ k ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
      b^k ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → 10*x lo ≤ 3*b^(k+1) →
      ExactPortion b g lo hi x → allow p → PortionPhase b g lo hi x p →
        10*x hi ≤ 3*b*b^(k+1) := by
  obtain ⟨N,small⟩ := below hb top span gcap rot peak fast (Int.le_refl _)
  refine ⟨N,?_⟩
  intro k hk lo hi x p beginAt order stop init seg ok phase
  have upper := small k hk beginAt order stop init seg ok phase
  have size : 10*H b ≤ 3*b := Nat.mul_div_le _ _
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt upper))
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ size)

end Classification.General.PreDelay

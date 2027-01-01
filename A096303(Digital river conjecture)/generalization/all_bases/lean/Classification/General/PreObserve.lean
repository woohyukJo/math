import Classification.General.PreObserveBand

/-!
The final nonnegative portion at either observation in VariableHeights §4.
P=b^(k+2), Q=b^(k+1), R=b^k. The left case includes the output of
the input at (A-d+1)R. The right case includes the deadline Q itself.
The threshold is uniform in all A in [d,g] and in all admissible
choices of J. Fresh entries are allowed in both intervals.
-/
namespace Classification.General.PreObserve
open Matched LinePortion

variable {R₀ : Nat}
variable {b L k lo hi J : Nat} {A g d p : Int} {x : Nat → Nat} {allow : Int → Prop}

def width (b : Nat) (g A : Int) := (10*((g-A).toNat+2)+3*b+9)/10
def length (d A : Int) := (A-d).toNat+2

theorem space (hb : 128 ≤ b) (span : 5*(g-d) ≤ 3*(b:Int)) (low : d ≤ A)
    (high : A ≤ g) :
    width b g A < b ∧ length d A ≤ b ∧ 12*length d A < 11*(b-width b g A) := by
  unfold width length
  omega

theorem height (hj : (J:Int) ≤ g-A)
    (entry : 10*x lo ≤ (10*(J+2)+3*b)*b^(k+1)) :
    x lo ≤ width b g A*b^(k+1) := by
  have big : 10*(J+2)+3*b ≤ 10*width b g A := by unfold width; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans entry (Nat.mul_le_mul_right _ big)

def Safe (b : Nat) (g d A : Int) (allow : Int → Prop) (k : Nat) :=
  ∀ {J lo hi : Nat} {x : Nat → Nat} {p : Int},
    (J:Int) ≤ g-A → lo ≤ hi → hi ≤ b^(k+1) →
    (hi ≤ ((A-d).toNat+1)*b^k+1 ∨ b^(k+1)-b^k ≤ lo) →
    10*x lo ≤ (10*(J+2)+3*b)*b^(k+1) →
    ExactPortion b A lo hi x → allow p → PortionPhase b A lo hi x p →
    x hi < b^(k+2)

theorem fixed (hb : 128 ≤ b) (span : 5*(g-d) ≤ 3*(b:Int)) (gcap : g ≤ ↑b)
    (rot : ∀ k, R₀ ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c)
    (low : d ≤ A) (high : A ≤ g) : ∃ N, ∀ k ≥ N, Safe b g d A allow k := by
  obtain ⟨fit,len,gap⟩ := space hb span low high
  have price := line_bound hb (by omega : g-d ≤ ↑b) gcap high peak fast
  have square : b ≤ b^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have long : 2 ≤ length d A := by unfold length; omega
  obtain ⟨I,left⟩ := eventual hb (by omega : 0 < length d A)
    (by omega) (Nat.le_of_lt fit) (by omega) rot price
  obtain ⟨H,right⟩ := eventual hb (by omega : b-1 < b)
    square (Nat.le_of_lt fit) (by omega) rot price
  refine ⟨I+H,?_⟩
  intro k hk J lo hi x p hj order stop whereAt entry seg ok phase
  have init := height hj entry
  have under : x lo < b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.lt_of_le_of_lt init (Nat.mul_lt_mul_of_pos_right fit (Nat.pow_pos (by omega)))
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,l,u,above,below⟩ := WidePrice.crossing order under hit
  have before := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k+1 ≤ k+2)
  have first : PortionHit b A (b^(k+2)) lo s x (b^(k+2)-s) (x s-b^(k+2)) :=
    ⟨l,seg.restrict (Nat.le_refl _) u,below,by omega,by omega⟩
  have tag := phase.restrict (Nat.le_refl _) u
  rcases whereAt with short|late
  · have pos : 0 < b^k := Nat.pow_pos (by omega)
    have total : s ≤ length d A*b^k := by
      rw [length,Nat.succ_mul ((A-d).toNat+1)]
      omega
    exact left k (by omega) first ok tag (by rw [Nat.zero_mul]; omega) total init
  rw [Nat.pow_succ'] at late stop
  exact right k (by omega) first ok tag (by rw [Nat.sub_mul,Nat.one_mul]; omega) (by omega) init

private theorem finite (m : Nat) (P : Nat → Nat → Prop)
    (each : ∀ i < m, ∃ n, ∀ k ≥ n, P i k) :
    ∃ N, ∀ k ≥ N, ∀ i < m, P i k := by
  induction m with
  | zero => exact ⟨0,by intros; omega⟩
  | succ m ih =>
    obtain ⟨N,prev⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨T,last⟩ := each m (Nat.lt_succ_self _)
    refine ⟨N+T,?_⟩
    intro k hk i lt
    by_cases eq : i=m
    · subst i
      exact last k (by omega)
    exact prev k (by omega) i (by omega)

theorem exclude (hb : 128 ≤ b) (span : 5*(g-d) ≤ 3*(b:Int)) (gcap : g ≤ ↑b)
    (rot : ∀ k, R₀ ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c) :
    ∃ N, ∀ k ≥ N, ∀ {A : Int} {J lo hi : Nat} {x : Nat → Nat} {p : Int},
      d ≤ A → A ≤ g → (J:Int) ≤ g-A → lo ≤ hi → hi ≤ b^(k+1) →
      (hi ≤ ((A-d).toNat+1)*b^k+1 ∨ b^(k+1)-b^k ≤ lo) →
      10*x lo ≤ (10*(J+2)+3*b)*b^(k+1) →
      ExactPortion b A lo hi x → allow p → PortionPhase b A lo hi x p → x hi < b^(k+2) := by
  by_cases empty : g < d
  · exact ⟨0,by intros; omega⟩
  let P (i k : Nat) := Safe b g d (d+↑i) allow k
  obtain ⟨N,all⟩ := finite ((g-d).toNat+1) P
    (fun i hi => fixed hb span gcap rot peak fast
      (by omega : d ≤ d+↑i) (by omega))
  refine ⟨N,?_⟩
  intro k hk A J lo hi x p low high hj order stop interval entry run ok phase
  have localTest : Safe b g d A allow k := by
    rw [show A=d+↑(A-d).toNat by omega]
    exact all k hk (A-d).toNat (by omega)
  exact localTest hj order stop interval entry run ok phase

end Classification.General.PreObserve

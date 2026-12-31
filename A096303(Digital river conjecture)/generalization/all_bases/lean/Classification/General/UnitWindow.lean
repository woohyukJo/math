import Classification.General.UnitDeadline
import Classification.General.UnitDepth

/-!
One local interface for all clock blocks in the loss induction.
A new positive stretch may start anywhere at height F. The larger
allowance V can only be used at an aligned boundary.
-/
namespace Classification.General.UnitTurn
open Matched UnitPrice

variable {b n w e j V F P lo hi : Nat} {c d p : Int} {x : Nat → Nat} {allow : Int → Prop}

def Window (b : Nat) (d : Int) (allow : Int → Prop) (j F V P : Nat) : Prop :=
  ∀ {c p : Int} {lo hi : Nat} {x : Nat → Nat}, c ≤ d-1 →
    lo ≤ hi → hi ≤ b^j → (x lo ≤ F ∨ (lo = 0 ∧ x lo ≤ V)) →
    ExactPortion b c lo hi x → allow p → PortionPhase b c lo hi x p →
      x hi < P ∧ (hi = b^j → x hi ≤ V ∧ (c ≤ d-2*↑(b-1 : Nat) → x hi ≤ F))

/-- For the final b^e inputs the complemented clock has at least
e+1 high digits of capacity, compared with e for the state. -/
theorem dissipate (hb : 3 ≤ b) (hc : c ≤ 0) (wide : e+e+1 ≤ j)
    (order : lo ≤ hi) (endtime : hi = b^j) (seg : ExactPortion b c lo hi x)
    (all : ∀ t, lo ≤ t → t ≤ hi → x t < b^e) : x hi ≤ x lo := by
  have base : 2 ≤ b := by omega
  have dec (t : Nat) (l : lo ≤ t) (u : t < hi) (late : hi-1-t < b^e) : x (t+1) < x t := by
    have height := digits_power_bound base (all _ l (Nat.le_of_lt u))
    have clock := digits_complement base j t (by omega)
    rw [← endtime] at clock
    have short := digits_power_bound base late
    have room := Nat.mul_le_mul_left (b-1) wide
    rw [Nat.mul_succ,Nat.mul_add] at room
    have step := seg _ l u
    unfold Chart.positive at step
    omega
  have back (k : Nat) (small : k ≤ b^e) (live : lo+k ≤ hi) : x hi+k ≤ x (hi-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := dec (hi-(k+1)) (by omega) (by omega) (by omega)
      rw [show hi-(k+1)+1=hi-k by omega] at h
      have := ih (by omega) (by omega)
      omega
  by_cases long : lo+b^e ≤ hi
  · have := back _ (Nat.le_refl _) long
    have := all (hi-b^e) (by omega) (by omega)
    omega
  have := back (hi-lo) (by omega) (by omega)
  rw [Nat.sub_sub_self order] at this
  omega

theorem long_window (hb : 43 ≤ b) (cost : d ≤ 1)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (seed : SmallPeak b (d-1) allow)
    (low : 17+4*w ≤ n) (high : n ≤ 20+4*w) :
    Window b d allow (15+2*w) (cap b n) (cap b n) (b^n) := by
  intro c p lo hi x le order stop initial seg ok phase
  have height : x lo ≤ cap b n := initial.elim id And.right
  have top : x lo ≤ (b-1)*n := by simpa only [cap,Nat.max_eq_right (by omega : 16 ≤ n)] using height
  have all (t : Nat) (l : lo ≤ t) (u : t ≤ hi) : x t < b^(7+w) :=
    depth_peak hb cost rot seed high le l (seg.restrict (Nat.le_refl _) u)
      ok (phase.restrict (Nat.le_refl _) u) top
  have limit := all hi order (Nat.le_refl _)
  refine ⟨Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  intro endtime
  have bound := dissipate (e:=7+w) (by omega : 3 ≤ b) (by omega)
    (by omega : 7+w+(7+w)+1 ≤ 15+2*w) order endtime seg all
  exact ⟨Nat.le_trans bound height,fun _ => Nat.le_trans bound height⟩

/-- Parameters of a usable scale for one transfer. -/
structure Scale (b : Nat) (d : Int) (allow : Int → Prop) (n j V : Nat) : Prop where
  base : 43 ≤ b
  deep : 7 ≤ n
  cost : d ≤ 1
  level : j+2 ≤ n
  clock : 2*(b*(n+1)*b^j) < b^n
  rot : Rotates (b^j) allow
  restart : cap b n ≤ V
  strong : 3+j ≤ n ∨ V = cap b n
  window : Window b d allow j (cap b n) V (b^n)

theorem long_scale (hb : 43 ≤ b) (cost : d ≤ 1)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (seed : SmallPeak b (d-1) allow) (hn : 17 ≤ n) :
    ∃ j V, Scale b d allow n j V := by
  let w := (n-17)/4
  have low : 17+4*w ≤ n := by unfold w; omega
  have high : n ≤ 20+4*w := by unfold w; omega
  exact ⟨15+2*w,cap b n,hb,by omega,cost,by omega,depth_clock hb low high,
    rot _ (by omega),Nat.le_refl _,.inr rfl,long_window hb cost rot seed low high⟩

end Classification.General.UnitTurn

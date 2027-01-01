import Classification.General.PreTagWindow

/-! Exact local equations around the penultimate cut. A positive
offset is measured from Y and a deficit from Y-1. The two scales
in the complementary digit sums differ by D=b-1. -/
namespace Classification.General.PreTag
open PreTerminal

variable {b k a i j t r v : Nat} {c y : Mark} {x f : Nat → Nat}

theorem digit_left (hb : 2 ≤ b) {n u : Nat} (small : u < b^n) :
    digits b (T b n-1-u) + digits b u = b-1-1+H b n := by
  rw [T,digits_before_boundary hb (by omega) _ _ small,digits_small hb _ (by omega)]
  rfl

theorem digit_right (hb : 2 ≤ b) {n u : Nat} (small : u < b^n) :
    digits b (T b n+u) = b-1+digits b u := by
  rw [T,digits_prefix hb _ _ _ small,digits_small hb _ (by omega)]

theorem above (hb : 2 ≤ b) (small : r < b^(k+1)) :
    F b (Y b k+r) = Y b k+(b-1)+F b r := by
  have digit : digits b (Y b k+r)=b-1+digits b r := digit_right hb small
  unfold F
  omega

theorem below (hb : 2 ≤ b) (small : r < b^(k+1)) :
    F b (Y b k-1-r)+F b r+2 = Y b k+(b-1)+H b k+(b-1) := by
  have digit : digits b (Y b k-1-r)+digits b r=b-1-1+H b (k+1) := digit_left hb small
  have add : H b (k+1) = H b k+(b-1) := Nat.mul_succ _ _
  have := space_large hb k
  unfold F
  omega

namespace Window
variable (w : Window b a k c x)
include w

theorem update (l : T b k-c.lead ≤ t) (u : t < T b k+3) :
    x (t+1)+digits b t = F b (x t)+a := by
  have step := w.path t l u
  unfold Chart.positive at step
  unfold F
  omega

/-- Formula for r at clock −lead+1. -/
theorem start (hb : 2 ≤ b) (early : c.lead=j+1) (hit : c.miss=0)
    (small : c.gain < b^(k+1)) :
    x (T b k-j)+H b k = Y b k+F b c.gain+a+1+digits b j := by
  have := w.room
  have := time_large hb k
  have dig := digit_left hb (by omega : j < b^k)
  have state := w.state
  rw [hit,Nat.add_zero] at state
  have step := w.update (Nat.le_refl _) (by omega)
  rw [state,above hb small,show T b k-c.lead+1=T b k-j by omega,
    show T b k-c.lead=T b k-1-j by omega] at step
  omega

/-- The negative local clocks before the cut. -/
theorem descent (hb : 2 ≤ b) (live : j+1 ≤ c.lead)
    (state : x (T b k-1-j)+r+1=Y b k) (small : r < b^(k+1)) :
    x (T b k-j)+F b r+1 = Y b k+(b-1)+a+digits b j := by
  have := w.room
  have := time_large hb k
  have dig := digit_left hb (by omega : j < b^k)
  have gain := below hb small
  have step := w.update (t:=T b k-1-j) (by omega) (by omega)
  rw [show T b k-1-j+1=T b k-j by omega,
    show x (T b k-1-j)=Y b k-1-r by omega] at step
  omega

/-- A negative local input at clock zero or one. -/
theorem negative (hb : 2 ≤ b) (time : i ≤ 1)
    (state : x (T b k+i)+r+1=Y b k) (small : r < b^(k+1)) :
    x (T b k+i+1)+F b r+2+i = Y b k+H b k+(b-1)+a := by
  have := w.room
  have dig := digit_right hb (by omega : i < b^k)
  rw [digits_small hb i (by omega)] at dig
  have gain := below hb small
  have step := w.update (t:=T b k+i) (by omega) (by omega)
  rw [show x (T b k+i)=Y b k-1-r by omega] at step
  omega

/-- A positive local input at clock one or two. -/
theorem positive (hb : 3 ≤ b) (time : i ≤ 2)
    (state : x (T b k+i)=Y b k+r) (small : r < b^(k+1)) :
    x (T b k+i+1)+i=Y b k+F b r+a := by
  have := w.room
  have dig := digit_right (by omega : 2 ≤ b) (by omega : i < b^k)
  rw [digits_small (by omega : 2 ≤ b) i (by omega)] at dig
  have step := w.update (t:=T b k+i) (by omega) (by omega)
  rw [state,above (by omega) small] at step
  omega

end Window

theorem Apart.split (sep : Apart b k c y x f) (l : Window b a k c x) (u : Window b a k y f)
    (left : T b k-c.lead ≤ t) (right : T b k-y.lead ≤ t) (room : t < T b k+3) :
    F b (x t) ≠ F b (f t) := by
  intro bad
  have := l.update left room
  have := u.update right room
  exact sep (t+1) (by omega) (by omega) room (by omega)

theorem split_above (hb : 2 ≤ b) (left : r < b^(k+1)) (right : v < b^(k+1))
    (gap : F b (Y b k+r) ≠ F b (Y b k+v)) : F b r ≠ F b v := by
  rw [above hb left,above hb right] at gap
  omega

theorem split_below (hb : 2 ≤ b) (left : r < b^(k+1)) (right : v < b^(k+1))
    (gap : F b (Y b k-1-r) ≠ F b (Y b k-1-v)) : F b r ≠ F b v := by
  have := below hb left
  have := below hb right
  omega

end Classification.General.PreTag

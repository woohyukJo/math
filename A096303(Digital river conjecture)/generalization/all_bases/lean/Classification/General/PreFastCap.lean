import Classification.General.RadixWideCut
import Classification.General.PreNext
import Classification.General.PreLocal
import Classification.General.PreFourth

/-! NextFastTable §3, upper estimate in the first ordinary cell.
Adding one clock-width S to the height lowers price g+1 to g up
to the first attainment of B−S. This allows a launch of height
0.30B while using the existing first-speed exclusion. -/
namespace Classification.General.PreFast
open Matched LinePortion

def cut (g : Nat) (d : Int) := ((g:Int)-d).toNat+3
def width (b : Nat) := (3*b+9)/10+1

structure Cap (b g : Nat) (d : Int) (allow : Int → Prop) (L k : Nat) : Prop where
  base : 128 ≤ b
  price : g+1 ≤ b
  fit : cut g d < b
  rot : Rotates (b^k) allow
  peak : LinearPeak b d L allow
  small : L*(b*(k+3)+1) ≤ PreNext.entry (k+1)
  test : PreObserve.Exclusion b g allow 0 (cut g d) (width b) k

variable {b g L k t : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem caps {R₀ : Nat} (hb : 128 ≤ b) (span : Radix.Wide.Span b g d)
    (price : g+1 ≤ b) (rot : ∀ j, R₀ ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g ≤ c) :
    ∃ N, ∀ k ≥ N, Cap b g d allow L k := by
  have bound := span.bound
  have fit : cut g d < b := by unfold cut; omega
  have sq : b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨I,test⟩ := Radix.Wide.initial hb span (by omega) rot peak fast
    (Int.le_refl _) (by unfold cut;omega : 0<cut g d) (by omega)
    (by unfold width;omega : width b≤b)
    (by intro;unfold cut width;omega) (by intro;unfold cut width;omega)
  refine ⟨I+R₀+8+2*(L*b)+2*(L*(b*3+1)),?_⟩
  intro k hk
  refine ⟨hb,price,fit,rot k (by omega),peak,?_,test k (by omega)⟩
  have large := Nat.mul_le_mul_right k (by omega : 2*(L*b) ≤ k)
  rw [Nat.mul_assoc 2] at large
  have size := Nat.mul_le_mul (by omega : k ≤ k+1+1) (by omega : k+1 ≤ k+1+1)
  rw [Nat.mul_succ k k] at size
  rw [PreNext.entry,Nat.mul_add b k 3,Nat.add_assoc (b*k),Nat.mul_add L,
    ← Nat.mul_assoc L b]
  omega

namespace Cap
variable (h : Cap b g d allow L k)
include h

variable {lo a : Nat}

theorem exclude (a1 : a≤1) (path : ExactPortion b (g+a:Nat) lo t x) (ok : allow p)
    (phase : PortionPhase b (g+a:Nat) lo t x p) (ord : lo≤t)
    (start : a*b^(k+1)+x lo ≤ width b*b^(k+1)) (time : t ≤ cut g d*b^k) :
    a*b^(k+1)+x t < b^(k+2) := by
  have hb := h.base
  have base : 2 ≤ b := by omega
  have less : a*b^(k+1)+x lo < b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.lt_of_le_of_lt start (Nat.mul_lt_mul_of_pos_right (by unfold width;omega)
      (Nat.pow_pos (by omega)))
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨s,l,u,hit,prior⟩ := WidePrice.crossing (x:=fun j => a*b^(k+1)+x j) ord less high
  obtain ⟨moved,tag⟩ := WidePrice.add_head (k:=k+1) base
    (path.restrict (Nat.le_refl _) u) (phase.restrict (Nat.le_refl _) u)
    prior a rfl (by omega)
  rw [show (↑(g+a:Nat):Int)-↑a=g by omega] at moved tag
  have fit := h.fit
  have inside := Nat.mul_le_mul_right (b^k) (Nat.le_of_lt fit)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at inside
  have := Nat.pow_le_pow_right (by omega : 0<b) (by omega : k+1≤k+2)
  have seg : PortionHit b g (b^(k+2)) lo s (fun j => a*b^(k+1)+x j)
      (b^(k+2)-s) (a*b^(k+1)+x s-b^(k+2)) :=
    ⟨l,moved,prior,by omega,by omega⟩
  exact h.test seg ok tag (by simp) (by omega) start

theorem linear (a1 : a≤1) (path : ExactPortion b (g+a:Nat) lo t x) (ok : allow p)
    (phase : PortionPhase b (g+a:Nat) lo t x p) (ord : lo≤t)
    (start : a*b^(k+1)+x lo ≤ width b*b^(k+1)) (stop : t≤b^(k+1)) :
    x t ≤ b^(k+2)+L*(b*(k+3)+1) := by
  have hb := h.base
  have base : 2≤b := by omega
  have init : x lo<b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    apply Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) start)
    exact Nat.mul_lt_mul_of_pos_right (by unfold width;omega) (Nat.pow_pos (by omega))
  have small := h.small
  have size : PreNext.entry (k+1) < b^(k+2) := by
    have le := pow_grows (by decide : 2 ≤ 2) (k+2)
    have high := Nat.mul_lt_mul_of_lt_of_lt le le
    rw [← Nat.mul_pow] at high
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_lt_of_le high (Nat.pow_le_pow_left (by omega) _))
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : b^(k+2) ≤ x t
    · have budget : (b-1)*(k+2)+(g+a:Nat) ≤ b*(k+3) := by
        have := Nat.mul_le_mul_right (k+2) (Nat.sub_le b 1)
        have := h.price
        rw [Nat.mul_succ b (k+2)]
        omega
      obtain ⟨i,first,u,snap,above⟩ := UnitTurn.last_entry ord
        (by omega : x lo ≤ b^(k+2)+b*(k+3)) (fun j l r low => by
          have step := path.growth base l r low
          rw [Int.toNat_ofNat] at step
          omega) hit
      let T := cut g d*b^k
      have time : T ≤ i := by
        apply Nat.le_of_not_gt
        intro before
        have := h.exclude a1 (path.restrict (Nat.le_refl _) u) ok (phase.restrict (Nat.le_refl _) u)
          first start (Nat.le_of_lt before)
        have := above i (Nat.le_refl _) u
        omega
      have under (j) (l : i ≤ j) (r : j < t) : x j < b^(k+2)+b^(k+2) := by
        have := ih j r (path.restrict (Nat.le_refl _) (by omega))
          (phase.restrict (Nat.le_refl _) (by omega)) (by omega) (by omega)
        omega
      have hd : digits b T=cut g d := (digits_shift base _ _).trans (digits_small base _ h.fit)
      have cheap : coefficient b (g+a:Nat) T (b^(k+2)) ≤ d-1 := by
        rw [coefficient,hd,WidePrice.digit_one base]
        unfold cut
        omega
      have clock (j : Nat) (l : i ≤ j) (r : j < t) :
          digits b j=digits b T+digits b (j-T) := by
        rw [hd]
        exact PreTerminal.remove (k:=k) base (by unfold T at time; omega) (by omega)
      obtain ⟨seg,norm⟩ := WidePrice.strip base (path.restrict first (Nat.le_refl _))
        (phase.restrict first (Nat.le_refl _)) time (by omega) above clock
        (fun j l r => digits_remove (k:=k+2) base (Nat.dvd_refl _)
          (above j l (Nat.le_of_lt r)) (under j l r))
      have law := h.peak cheap (by omega : i-T ≤ t-T) seg (h.rot T (Nat.dvd_mul_left _ _) p ok) norm
      rw [drop_eval x _ time,drop_eval x _ (Nat.le_trans time u)] at law
      have := Nat.mul_le_mul_left L (by omega : x i-b^(k+2)+1 ≤ b*(k+3)+1)
      omega
    omega

omit h in
private theorem origin {v : Nat} (init : 10*v ≤ 3*b^(k+2)) :
    1*b^(k+1)+v ≤ width b*b^(k+1) := by
  have bound := Nat.mul_le_mul_right (b^(k+1)) (by unfold width;omega :
    10+3*b ≤ 10*width b)
  rw [Nat.add_mul,Nat.mul_assoc 3,← Nat.pow_succ' (n:=k+1),
    show (k+1).succ=k+2 by omega,Nat.mul_assoc 10] at bound
  rw [Nat.one_mul];omega

theorem early (path : ExactPortion b (g+1:Nat) 0 t x) (ok : allow p)
    (phase : PortionPhase b (g+1:Nat) 0 t x p)
    (init : 10*x 0 ≤ 3*b^(k+2)) (time : t ≤ cut g d*b^k) :
    b^(k+1)+x t < b^(k+2) := by
  have start := origin init
  simpa only [Nat.one_mul] using h.exclude (Nat.le_refl 1) path ok phase
    (Nat.zero_le _) start time

theorem upper (path : ExactPortion b (g+1:Nat) 0 t x) (ok : allow p)
    (phase : PortionPhase b (g+1:Nat) 0 t x p) (init : 10*x 0 ≤ 3*b^(k+2))
    (stop : t ≤ b^(k+1)) :
    x t ≤ b^(k+2)+PreNext.entry (k+1) := by
  have start := origin init
  exact Nat.le_trans (h.linear (Nat.le_refl 1) path ok phase (Nat.zero_le _) start stop)
    (Nat.add_le_add_left h.small _)

end Cap
end Classification.General.PreFast

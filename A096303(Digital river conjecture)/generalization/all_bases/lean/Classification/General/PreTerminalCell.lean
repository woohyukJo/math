import Classification.General.PreTerminalShift

/-! The early part of one cell is too short to cross. On the
remaining part the shifted price is at most d-1, so a crossing
keeps only a linear excess. No actual line at g is required. -/
namespace Classification.General.PreTerminal.Stage
open Matched Projection

variable {b k L U q lo hi : Nat} {d g p : Int} {allow : Int → Prop} {x : Nat → Nat}

private theorem cut (hb : 2 ≤ b) (hk : 1 ≤ k) (v : Nat) (hv : v < b) (hq : q < b)
    (path : ExactPortion b g lo hi x) (phase : PortionPhase b g lo hi x p)
    (start : q*b^k+v*b^(k-1) ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ (q+1)*b^k)
    (above : ∀ t, lo ≤ t → t ≤ hi → (q+1)*b^(k+1) ≤ x t)
    (under : ∀ t, lo ≤ t → t < hi → x t < (q+1)*b^(k+1)+b^(k+1)) :
    let T := q*b^k+v*b^(k-1)
    let Y := (q+1)*b^(k+1)
    let c := coefficient b g T Y
    c ≤ g+1-v ∧ ExactPortion b c (lo-T) (hi-T) (drop T Y x) ∧
      PortionPhase b c (lo-T) (hi-T) (drop T Y x) ((2:Int)^T*p) := by
  let T := q*b^k+v*b^(k-1)
  let Y := (q+1)*b^(k+1)
  have hd : digits b T = q+v := by
    have fit := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (n:=k-1) (by omega : 0 < b))
    rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel hk] at fit
    rw [show T=q*b^k+v*b^(k-1) by rfl,digits_prefix hb q k _ fit,
      digits_shift hb,digits_small hb v hv,digits_small hb q hq]
  have hy : digits b Y ≤ q+1 := by
    rw [show Y=(q+1)*b^(k+1) by rfl,digits_shift hb]
    by_cases lt : q+1 < b
    · exact Nat.le_of_eq (digits_small hb _ lt)
    rw [show q+1=b by omega]
    have := WidePrice.digit_one hb 1
    rw [Nat.pow_one] at this
    omega
  change coefficient b g T Y ≤ _ ∧ _
  refine ⟨by unfold coefficient; omega,WidePrice.strip hb path phase start (by omega)
    above ?_ ?_⟩
  · intro t l u
    rw [Nat.succ_mul] at stop
    have main := digits_remove (k:=k) hb (Nat.dvd_mul_left (b^k) q)
      (by omega : q*b^k ≤ t) (by omega)
    have tail := remove (k:=k-1) (q:=v) (t:=t-q*b^k) hb (by omega)
      (by rw [Nat.sub_add_cancel hk]; omega)
    rw [digits_shift hb,digits_small hb q hq,tail,Nat.sub_sub] at main
    change digits b t = digits b T+_
    rw [hd,main,Nat.add_assoc]
  intro t l u
  exact digits_remove (k:=k+1) hb (Nat.dvd_mul_left _ _) (above t l (Nat.le_of_lt u)) (under t l u)

variable (h : Stage b g d allow L U k)
include h

private theorem tooShort (hq : q < b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (start : q*b^k ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ (q+1)*b^k)
    (small : x lo ≤ q*b^(k+1)+b^(k+1)/20)
    (hit : (q+1)*b^(k+1) ≤ x hi) : q*b^k+early d g*b^(k-1) < hi := by
  have hk : 1 ≤ k := by have := h.base; have := h.large; omega
  have hb := h.hb
  have big := h.smallEntry
  have freshBound := fresh b L k
  have short := h.jump
  have top : q*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have low : x lo < (q+1)*b^(k+1) := by rw [Nat.succ_mul]; omega
  obtain ⟨s,ls,us,last,before⟩ := WidePrice.crossing ord low hit
  have cross : q*b^(k+1) ≤ x s := by rw [Nat.succ_mul] at last; omega
  obtain ⟨i,l,u,snap,above⟩ := UnitTurn.last_entry (Nat.le_of_lt ls) small
    (fun j jl ju jl' => by
      have := path.growth hb jl (Nat.lt_of_lt_of_le ju us) (Nat.lt_of_lt_of_le jl' top)
      omega) cross
  have less : i < s := by
    by_cases eq : i=s
    · rw [eq] at snap
      rw [Nat.succ_mul] at last
      omega
    omega
  have shifted := h.reach (path.restrict l us) (Nat.le_trans start l)
    (Nat.le_trans us stop) hq above (fun t a c => before t (Nat.le_trans l a) c)
  have norm := tag hb (phase.restrict l us) (Nat.le_trans start l) u above
  let T := q*b^k
  let Y := q*b^(k+1)
  have earlyHit : PortionHit b g (b^(k-1+2)) (i-T) (s-T) (drop T Y x)
      (b^(k+1)-(s-T)) (x s-Y-b^(k+1)) := by
    rw [show k-1+2=k+1 by omega]
    unfold T Y
    refine ⟨by omega,shifted,?_,?_,?_⟩
    · intro t a c
      have ht := before (q*b^k+t) (by omega) (by omega)
      rw [Nat.succ_mul] at ht
      unfold drop
      omega
    · have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ k+1)
      rw [Nat.succ_mul] at stop
      omega
    rw [drop_eval x _ (by omega)]
    rw [Nat.succ_mul] at last
    omega
  have size : drop T Y x (i-T) ≤ width b*b^(k-1+1) := by
    rw [drop_eval x _ (by unfold T; omega),Nat.sub_add_cancel hk]
    have cap := Nat.mul_le_mul_right (b^k) (by unfold width; omega : b ≤ 20*width b)
    rw [Nat.mul_assoc,← Nat.pow_succ',Nat.succ_eq_add_one] at cap
    unfold Y
    omega
  apply Nat.lt_of_not_ge
  intro tooEarly
  exact h.forbid earlyHit (h.phase ok q) norm (by rw [Nat.zero_mul]; omega)
    (by unfold T; omega) size

theorem cell (hq : q < b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (start : q*b^k ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ (q+1)*b^k)
    (small : x lo ≤ q*b^(k+1)+b^(k+1)/20) :
    x hi ≤ (q+1)*b^(k+1)+entry b L k := by
  have hk : 9 ≤ k := by have := h.base; have := h.large; omega
  have big := h.smallEntry
  have top : (q+1)*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ hq
  induction hi using Nat.strongRecOn with
  | ind t ih =>
    by_cases hit : (q+1)*b^(k+1) ≤ x t
    · have init : x lo ≤ (q+1)*b^(k+1)+b*(k+2) := by rw [Nat.succ_mul]; omega
      obtain ⟨i,l,u,snap,above⟩ := UnitTurn.last_entry ord init
        (fun j jl ju jl' => by
          have := path.growth h.hb jl ju (Nat.lt_of_lt_of_le jl' top)
          have := h.jump
          omega) hit
      let T := q*b^k+early d g*b^(k-1)
      let Y := (q+1)*b^(k+1)
      have time : T ≤ i := Nat.le_of_lt (h.tooShort hq
        (path.restrict (Nat.le_refl _) u) ok (phase.restrict (Nat.le_refl _) u)
        start l (Nat.le_trans u stop) small (above i (Nat.le_refl _) u))
      have near (j : Nat) (lj : i ≤ j) (uj : j < t) : x j < Y+b^(k+1) := by
        have := ih j uj (path.restrict (Nat.le_refl _) (Nat.le_of_lt uj))
          (phase.restrict (Nat.le_refl _) (Nat.le_of_lt uj)) (by omega) (by omega)
        unfold Y
        omega
      obtain ⟨cheap,moved,norm⟩ := cut h.hb (by omega) _ h.fit hq
        (path.restrict l (Nat.le_refl _)) (phase.restrict l (Nat.le_refl _)) time u
        stop above near
      have mult : b^(k-1) ∣ T := by
        have dv := Nat.pow_dvd_pow b (show k-1 ≤ k by omega)
        exact Nat.dvd_add (Nat.dvd_trans dv (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_left _ _)
      have newCost : coefficient b g T Y ≤ d-1 := by
        change coefficient b g T Y ≤ g+1-early d g at cheap
        unfold early at cheap
        omega
      have law := h.peak newCost (by omega : i-T ≤ t-T) moved
        (h.rot (k-1) (by omega) T mult p ok) norm
      rw [drop_eval x Y (Nat.le_trans time u),drop_eval x Y time] at law
      have more := Nat.mul_le_mul_left L
        (show x i-Y+1 ≤ b*(k+2)+1 by unfold Y; omega)
      unfold entry
      rw [Nat.succ_mul L]
      unfold Y at law more
      omega
    omega

/-- Every reachable simple deadline, including an endpoint strictly
before it, admits a linear upper excess if the initial height is small. -/
theorem cap (hq : q ≤ b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (ord : lo ≤ hi) (stop : hi ≤ q*b^k) (small : 20*x lo ≤ b^(k+1)) :
    x hi ≤ q*b^(k+1)+b^(k+1)/20 ∧ (1 ≤ q → x hi ≤ q*b^(k+1)+entry b L k) := by
  have big := h.smallEntry
  induction q generalizing hi with
  | zero =>
    rw [Nat.zero_mul] at stop
    rw [Nat.zero_mul,show hi=lo by omega]
    omega
  | succ q ih =>
    have lower (j : Nat) (lj : lo ≤ j) (uj : j ≤ hi) (late : j ≤ q*b^k) :=
      (ih (by omega) (path.restrict (Nat.le_refl _) uj)
        (phase.restrict (Nat.le_refl _) uj) lj late).1
    by_cases short : hi ≤ q*b^k
    · have := lower hi ord (Nat.le_refl _) short
      rw [Nat.succ_mul]
      omega
    let i := max lo (q*b^k)
    have l : lo ≤ i := Nat.le_max_left _ _
    have u : i ≤ hi := by unfold i; omega
    have atStart : x i ≤ q*b^(k+1)+b^(k+1)/20 := by
      by_cases step : lo ≤ q*b^k
      · rw [show i=q*b^k by unfold i; omega]
        exact lower _ step (by omega) (Nat.le_refl _)
      rw [show i=lo by unfold i; omega]
      omega
    have := h.cell (show q < b by omega) (path.restrict l (Nat.le_refl _)) ok
      (phase.restrict l (Nat.le_refl _)) (Nat.le_max_right _ _) u stop atStart
    change x hi ≤ (q+1)*b^(k+1)+b^(k+1)/20 ∧ (1 ≤ q+1 → x hi ≤ (q+1)*b^(k+1)+entry b L k)
    omega

end Classification.General.PreTerminal.Stage

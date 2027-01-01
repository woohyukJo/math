import Classification.General.PreLongPlan

/-! Remove the two leading digits on a final excess. A large
initial excess uses the passage test, while a small or freshly
entered one uses the terminal alternative. -/
namespace Classification.General.PreLong

open Physical.Pre Matched
variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}
variable {T Y j : Nat}

theorem space (_hb : 128 ≤ b) (H : Nat) : pivotHeight b H ≤ b^(H+1) := by
  rw [pivotHeight,Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem state (hb : 128 ≤ b) (hv : v < b) (above : v*b^H ≤ j) (last : j < pivotHeight b H) :
    digits b j = digits b (v*b^H) + digits b (j-v*b^H) := by
  have eq := PreShort.top_digit (by omega : 2 ≤ b) (by omega : 1 ≤ H+1) hv (t := j)
    (by rw [Nat.add_sub_cancel]; exact above) (Nat.lt_of_lt_of_le last (space hb _))
  rwa [Nat.add_sub_cancel] at eq

namespace Plan
variable (plan : Plan b H g K c allow)
include plan

theorem shift_price (hu : u < b) (hv : v < b) (time : T = u*b^(H-1)) (height : Y = v*b^H) :
    Matched.coefficient b A T Y = A+v-u := by
  have hb' : 2 ≤ b := by have := plan.src.base; omega
  rw [Matched.coefficient,time,height,digits_shift hb',digits_shift hb',
    digits_small hb' v hv,digits_small hb' u hu]

theorem force_hit (hu : u < b) (hv : v < b) (time : T = u*b^(H-1)) (height : Y = v*b^H)
    (price : A+v-u = ↑g) (goal : Y+j*b^H = pivotHeight b H) (hj : 1 ≤ j) (cap : j < b)
    (path : BeforeTop b A (pivotHeight b H) T t x) (endAt : t ≤ b^H)
    (ok : allow p) (phase : PortionPhase b A T t x p)
    (large : (↑(b^H : Nat) : Int) ≤ 1000*((x T : Int)-Y))
    (late : T+(j+1)*b^(H-1) < t) : False := by
  have hb := plan.src.base
  have deep := plan.room.large
  have hb' : 2 ≤ b := by omega
  let y := fun r => (x (T+r) : Int)-↑Y
  have allow' := plan.src.rot (H-1) (by omega) T (by rw [time]; exact Nat.dvd_mul_left _ _) p ok
  have norm : Chart.Normal b g ⟨0,y 0⟩ ((2 : Int)^T*p) := by
    have e := normal_drop (x := x) (T := T) (Y := Y) hb' (Nat.le_refl T) (by omega)
      (phase T (Nat.le_refl _) (by omega))
    rw [plan.shift_price hu hv time height,price,Nat.sub_self,drop,Nat.add_zero,
      show (↑(x T-Y : Nat) : Int)=y 0 by unfold y;rw [Nat.add_zero];omega] at e
    exact e
  have step (r : Nat) (hr : r < (j+1)*b^(H-1)) (pos : 0 ≤ y r) :
      y (r+1) = Chart.positive b g r (y r).toNat := by
    have z : Y ≤ x (T+r) := by unfold y at pos; omega
    have h := path.below (T+r) (by omega) (by omega)
    have d := state hb hv (height ▸ z) h
    rw [← height] at d
    have e := PreShort.top_digit hb' (by omega : 1 ≤ H) hu (t := T+r)
      (by rw [← time]; omega) (by omega)
    rw [← time,Nat.add_sub_cancel_left] at e
    have move := path.portion (T+r) (by omega) (by omega)
    rw [Chart.positive,d,e] at move
    have coeff := plan.shift_price (A := A) hu hv time height
    unfold Matched.coefficient at coeff
    unfold y
    rw [Chart.positive,← Nat.add_assoc,
      show ((x (T+r) : Int)-↑Y).toNat = x (T+r)-Y by omega]
    omega
  obtain ⟨r,hr,hit⟩ := plan.force j hj cap _ y allow' norm large step
  have := path.below (T+r) (by omega) (by omega)
  unfold y at hit
  omega

theorem excess (hu : u < b) (hv : v < b) (time : T = u*b^(H-1)) (height : Y = v*b^H)
    (price : A+v-u = ↑g) (high : A ≤ ↑b)
    (goal : Y+j*b^H = pivotHeight b H) (hj : 2 ≤ j) (cap : j < b)
    (path : BeforeTop b A (pivotHeight b H) s t x) (endAt : t ≤ b^H)
    (ok : allow p) (phase : PortionPhase b A s t x p)
    (start : T ≤ s) (ord : s ≤ t) (small : T < s → x s ≤ Y+b^H/20)
    (late : T+(j+1)*b^(H-1) < t) :
    10*x t ≤ (10*v+20+3*b)*b^H := by
  have hb := plan.src.base
  have hb' : 2 ≤ b := by omega
  have deep := plan.room.large
  have init : x s ≤ Y+b^H/20 := by
    rcases Nat.eq_or_lt_of_le start with eq|lt
    · subst s
      apply Nat.le_of_not_gt
      intro large
      exact plan.force_hit hu hv time height price goal (by omega) cap path endAt ok phase (by omega) late
    exact small lt
  have formula : (10*v+20+3*b)*b^H = 10*Y+(20+3*b)*b^H := by
    rw [height,Nat.add_assoc,Nat.add_mul,Nat.mul_assoc 10]
  rw [formula]
  by_cases low : x t < Y
  · omega
  have room := plan.room.fit
  have jump := plan.room.increment high
  have top : BeforeTop b A (b^(H+1)) s t x :=
    ⟨path.portion,fun r h d => Nat.lt_of_lt_of_le (path.below r h d) (space hb _)⟩
  obtain ⟨w,hw,hw',entry,above⟩ := top.excess_start hb' (Nat.le_refl _) ord (Nat.le_refl _)
    init (by omega) (by omega)
  have clock (r : Nat) (l : w ≤ r) (e : r < t) :
      digits b r = digits b T + digits b (r-T) := by
    rw [time]
    exact PreShort.top_digit hb' (by omega) hu (by rw [← time]; omega) (by omega)
  have pos (r : Nat) (l : w ≤ r) (e : r < t) :
      digits b (x r) = digits b Y + digits b (x r-Y) := by
    rw [height]
    exact state hb hv (by rw [← height]; exact above _ l (by omega))
      (path.below r (by omega) e)
  obtain ⟨run,tag⟩ := WidePrice.strip hb' (path.portion.restrict hw (Nat.le_refl _))
    (phase.restrict hw (Nat.le_refl _)) (by omega : T ≤ w) (by omega) above clock pos
  rw [plan.shift_price hu hv time height,price] at run tag
  have allowed := plan.src.rot (H-1) (by omega) T (by rw [time]; exact Nat.dvd_mul_left _ _) p ok
  have first : 20*drop T Y x (w-T) ≤ b^(H-1+1) := by
    rw [drop_eval _ _ (by omega : T ≤ w),Nat.sub_add_cancel (by omega : 1 ≤ H)]
    omega
  have under (r : Nat) (l : w-T ≤ r) (e : r < t-T) : drop T Y x r < j*b^(H-1+1) := by
    have := path.below (T+r) (by omega) (by omega)
    have := above (T+r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ H),drop]
    omega
  have bound := plan.small hj cap (by omega : w-T ≤ t-T) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ H)]; omega) first run allowed tag under
  rw [Nat.sub_add_cancel (by omega : 1 ≤ H),drop_eval _ _ (by omega : T ≤ t)] at bound
  omega

end Plan
end Classification.General.PreLong

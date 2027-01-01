import Classification.General.PreFourthZero

/-!
At price g+3 remove one spatial cell and four clock cells. The
remaining ordinary comparison is at g. A high record would force a
second hit, so the low terminal bound applies after the last reset.
-/
namespace Classification.General.PreFourth

open PreShort PreTerminal Matched

variable {b g L U k K : Nat} {d : Int} {allow : Int → Prop}

def LastFour (b g : Nat) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {lo : Nat} {x : Nat → Nat} {p : Int},
    lo ≤ (b-4)*b^k → 20*x lo ≤ b^(k+1) →
    ExactPortion b g lo ((b-4)*b^k) x → allow p → PortionPhase b g lo ((b-4)*b^k) x p →
    (∀ t, lo ≤ t → t ≤ (b-4)*b^k → x t < (b-10)*b^(k+1)) →
    10*x ((b-4)*b^k) ≤ (20+3*b)*b^(k+1)

theorem terminal4 (h : Stage b g d allow L U k) (stable : Stable b g allow L U k) :
    LastFour b g allow k := by
  intro lo x p ord small path ok phase under
  have hb := h.base
  have two := Nat.mul_le_mul_right (b^k) (by omega : 2 ≤ b-4)
  have stop : (b-4)*b^k ≤ b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  by_cases behind : x (max lo (2*b^k)) + gap b U k < 2*b^(k+1)
  · exact h.lowCase path ok phase ord two stop behind
  have start : lo ≤ 2*b^k := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at behind
    have := h.smallGap
    omega
  rw [Nat.max_eq_right start] at behind
  obtain ⟨t,c,miss,a⟩ := first start (Nat.le_of_not_gt behind)
  have time := a.clock
  have limit : t ≤ (b-4)*b^k := by omega
  have present := h.project (q := 1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) limit) ok (phase.restrict (Nat.le_refl _) limit) small
    (c := c) (Nat.le_trans miss (gap_mono b U (by omega : k ≤ k+1))) a
  obtain ⟨j,y,hj,hj',next,_,value⟩ := h.chain stable present (by decide : 2 ≤ 2)
    (by omega : 2 ≤ b-4) (by omega) (path.restrict a.ord (Nat.le_refl _))
    ⟨a.clock,a.value⟩ (Nat.le_refl _)
  have lo' := a.ord
  have upper := under j (by omega) hj'
  have loss := Nat.le_trans next.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have cost := h.small
  rw [Nat.sub_mul] at value upper
  omega

theorem terminals (src : Input b g K d allow) :
    ∃ N, ∀ k ≥ N, LastFour b g allow k := by
  have hb := src.base
  have hg := src.high
  have large := src.low
  have high : (g : Int) ≤ ↑b := by omega
  have delay : Delay b g allow :=
    PreDelay.bound hb src.top src.span high src.rot src.peak src.speed
  obtain ⟨U,N,all⟩ := stages hb (by have := src.span;omega) src.below (by omega) high src.rot src.peak src.speed delay
  obtain ⟨H,room,stable⟩ := stabilize all
  refine ⟨H,?_⟩
  intro k hk lo x p ord
  exact terminal4 (all k (by omega)) (stable k hk) (x := x) (p := p) ord

variable {b k g K j s L T : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem time4 (hb : 128 ≤ b) (clock : T = 4*b^k) : T+(b-4)*b^k = b^(k+1) := by
  rw [clock,← Nat.add_mul,Nat.add_sub_of_le (by omega),Nat.pow_succ']

theorem price4 (hb : 128 ≤ b) (clock : T = 4*b^k) (g : Nat) :
    coefficient b (↑g+3) T (b^(k+1)) = g := by
  have hb' : 2 ≤ b := by omega
  rw [coefficient,clock,WidePrice.digit_one hb',digits_shift hb',digits_small hb' _ (by omega)]
  omega

theorem small4 (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (clock : T = 4*b^k)
    (run : ExactPortion b (↑g+3) s (b^(k+1)) x)
    (ok : allow p) (phase : PortionPhase b (↑g+3) s (b^(k+1)) x p)
    (miss : ∀ j, s ≤ j → j ≤ b^(k+1) → x j < pivot b (k+1))
    (start : s ≤ T) : x T ≤ b^(k+1)+b^(k+1)/20 := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  have depth := room.long
  have wide := time4 hb clock
  have left := room8 hb k
  apply Nat.le_of_not_gt
  intro high
  let y := fun t => (x (T+t) : Int)-↑(b^(k+1) : Nat)
  have at0 : y 0 = (x T : Int)-↑(b^(k+1) : Nat) := rfl
  have norm : Chart.Normal b g ⟨0,y 0⟩ ((2 : Int)^T*p) := by
    have e := normal_drop (x := x) (T := T) (Y := b^(k+1)) hb' (Nat.le_refl T)
      (by omega) (phase T start (by omega))
    rw [price4 hb clock g, Nat.sub_self, drop, Nat.add_zero,
      show (↑(x T-b^(k+1) : Nat) : Int) = y 0 by omega] at e
    exact e
  have allow' := src.rot k (by omega) T (by rw [clock]; exact Nat.dvd_mul_left _ _) p ok
  have short := Nat.mul_le_mul_right (b^k) (by omega : b-10+1 ≤ b-4)
  have step (t : Nat) (ht : t < (b-10+1)*b^k) (positive : 0 ≤ y t) :
      y (t+1) = Chart.positive b g t (y t).toNat := by
    have low : b^(k+1) ≤ x (T+t) := by unfold y at positive; omega
    have under := miss (T+t) (by omega) (by omega)
    have state := state8 hb low under
    have clockCost := top_digit hb' (by omega : 1 ≤ k+1) (by omega : 4 < b)
      (t := T+t) (by rw [Nat.add_sub_cancel,← clock]; omega) (by omega)
    rw [Nat.add_sub_cancel,← clock,Nat.add_sub_cancel_left] at clockCost
    have e := run (T+t) (by omega) (by omega)
    have price := price4 hb clock g
    unfold coefficient at price
    rw [Chart.positive,state,clockCost] at e
    unfold y
    rw [Chart.positive,← Nat.add_assoc,
      show ((x (T+t) : Int)-↑(b^(k+1) : Nat)).toNat = x (T+t)-b^(k+1) by omega]
    omega
  obtain ⟨t,ht,hit⟩ := pass _ y allow' norm (by omega) step
  have := miss (T+t) (by omega) (by omega)
  unfold y at hit
  omega

theorem after3 (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (last : LastFour b g allow k)
    (start : s ≤ b^(k+1)) (init : 20*x s ≤ b^(k+1))
    (run : ExactPortion b (↑g+3) s (b^(k+1)) x)
    (ok : allow p) (phase : PortionPhase b (↑g+3) s (b^(k+1)) x p)
    (miss : ∀ j, s ≤ j → j ≤ b^(k+1) → x j < pivot b (k+1)) :
    x (b^(k+1)) ≤ row30 b*b^(k+1) := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  have hl := room.long
  let T := 4*b^k
  have wide := time4 hb (show T = 4*b^k from rfl)
  have left := room8 hb k
  by_cases short : x (b^(k+1)) < b^(k+1)
  · exact Nat.le_trans (Nat.le_of_lt short) (Nat.le_mul_of_pos_left _ (by unfold row30; omega))
  have entry : x (max s T) ≤ b^(k+1)+b^(k+1)/20 := by
    by_cases early : s ≤ T
    · rw [Nat.max_eq_right early]
      exact small4 src room pass rfl run ok phase miss early
    rw [Nat.max_eq_left (by omega : T ≤ s)]
    omega
  have top : BeforeTop b (↑g+3) (b^(k+1+1)) s (b^(k+1)) x := by
    refine ⟨run,?_⟩
    intro j h h'
    have := miss j h (by omega)
    have := room.space
    omega
  have cost := room.growth src.high (by decide : 7 ≤ 9)
  have fee := room.budget
  obtain ⟨u,hu,hu',small,above⟩ := top.excess_start hb' (Nat.le_max_left _ _)
    (by omega : max s T ≤ b^(k+1)) (Nat.le_refl _) entry (by omega) (by omega)
  have clock (j : Nat) (hj : u ≤ j) (endpt : j < b^(k+1)) :
      digits b j = digits b T+digits b (j-T) := by
    have e := top_digit hb' (by omega : 1 ≤ k+1) (by omega : 4 < b)
      (t := j) (by rw [Nat.add_sub_cancel]; change T ≤ j; omega) endpt
    rwa [Nat.add_sub_cancel] at e
  have space (j : Nat) (hj : u ≤ j) (endpt : j < b^(k+1)) :
      digits b (x j) = digits b (b^(k+1))+digits b (x j-b^(k+1)) :=
    state8 hb (above j hj (by omega)) (miss j (by omega) (by omega))
  obtain ⟨seg,tag⟩ := WidePrice.strip hb' (run.restrict (by omega : s ≤ u) (Nat.le_refl _))
    (phase.restrict (by omega) (Nat.le_refl _)) (by omega : T ≤ u) (by omega) above clock space
  have finish : b^(k+1)-T = (b-4)*b^k := by omega
  rw [price4 hb (show T = 4*b^k from rfl),finish] at seg tag
  have newLabel := src.rot k (by omega) T (Nat.dvd_mul_left _ _) p ok
  have first : 20*drop T (b^(k+1)) x (u-T) ≤ b^(k+1) := by
    rw [drop_eval _ _ (by omega : T ≤ u)]
    omega
  have inside (t : Nat) (ht : u-T ≤ t) (ht' : t ≤ (b-4)*b^k) :
      drop T (b^(k+1)) x t < (b-10)*b^(k+1) := by
    have := miss (T+t) (by omega) (by omega)
    have := above (T+t) (by omega) (by omega)
    unfold drop
    omega
  have bound := last (by omega) first seg newLabel tag inside
  rw [drop,wide] at bound
  have target := Nat.mul_le_mul_right (b^(k+1))
    (by unfold row30; omega : 30+3*b ≤ 10*row30 b)
  rw [Nat.add_mul,Nat.mul_assoc 10] at target
  rw [Nat.add_mul] at bound
  omega

theorem three (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (last : LastFour b g allow k)
    (window : Window b (k+1) L) (word : Word b (k+1) g 3 L allow x)
    (force : Force b (k+1) g 3 allow)
    (init : x 0 ≤ pivot b (k+1)+bill b (k+1)) (low : b^(k+1) ≤ 1000*x 0) :
    Entry6 b (k+1) (x (b^(k+1))) := by
  by_cases final : pivot b (k+1) ≤ x (b^(k+1))
  · exact Or.inr final
  obtain ⟨t,nonneg,ht,hit⟩ := word.hit force (Nat.zero_le _) low
  clear nonneg
  have latest : ∃ u, u < b^(k+1) ∧ pivot b (k+1) ≤ x u ∧
      ∀ j, u+1 ≤ j → j < b^(k+1) → x j < pivot b (k+1) := by
    generalize rem : b^(k+1)-t = n
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      by_cases later : ∃ j, t+1 ≤ j ∧ j < b^(k+1) ∧ pivot b (k+1) ≤ x j
      · obtain ⟨j,hj,hj',e⟩ := later
        exact ih (b^(k+1)-j) (by omega) j hj' e rfl
      exact ⟨t,ht,hit,fun j l u => Nat.lt_of_not_ge fun h => later ⟨j,l,u,h⟩⟩
  obtain ⟨u,hu,reach,below⟩ := latest
  have fresh := (word.reset room window src.high (by decide) init hu reach).2.2
  obtain ⟨p,ok,phase⟩ := word.phase
  apply Or.inl
  refine after3 src room pass last hu fresh (word.ordinary (Nat.le_refl _) below) ok
    (phase.restrict (Nat.zero_le _) (Nat.le_refl _)) ?_
  intro j hj hj'
  by_cases e : j = b^(k+1)
  · subst j
    omega
  exact below j hj (by omega)

end Classification.General.PreFourth

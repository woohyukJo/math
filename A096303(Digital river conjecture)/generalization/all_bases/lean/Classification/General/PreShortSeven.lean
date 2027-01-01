import Classification.General.PreShortPass

/-! Use the last actual reset in the q = 7 word. If the final value
is not a hit, the remaining comparison is ordinary. Its final excess
over H gives a short comparison at g with b−8 clock cells. -/
namespace Classification.General.PreShort

open Matched

variable {b k l g K s L : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem Input.after7 (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (last : Terminal b g allow k)
    (start : s ≤ b^(k+1)) (init : 20*x s ≤ b^(k+1))
    (run : ExactPortion b (↑g+7) s (b^(k+1)) x)
    (ok : allow p) (phase : PortionPhase b (↑g+7) s (b^(k+1)) x p)
    (miss : ∀ j, s ≤ j → j ≤ b^(k+1) → x j < pivot b (k+1)) :
    x (b^(k+1)) ≤ row30 b*b^(k+1) := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  have hl := room.long
  let T := 8*b^k
  have wide := time8 hb (show T = 8*b^k from rfl)
  have left := room8 hb k
  by_cases short : x (b^(k+1)) < b^(k+1)
  · exact Nat.le_trans (Nat.le_of_lt short) (Nat.le_mul_of_pos_left _ (by unfold row30; omega))
  have entry : x (max s T) ≤ b^(k+1)+b^(k+1)/20 := by
    by_cases early : s ≤ T
    · rw [Nat.max_eq_right early]
      exact src.small8 room pass rfl run ok phase miss early
    rw [Nat.max_eq_left (by omega : T ≤ s)]
    omega
  have top : BeforeTop b (↑g+7) (b^(k+1+1)) s (b^(k+1)) x := by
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
    have e := top_digit hb' (by omega : 1 ≤ k+1) (by omega : 8 < b)
      (t := j) (by rw [Nat.add_sub_cancel]; change T ≤ j; omega) endpt
    rwa [Nat.add_sub_cancel] at e
  have space (j : Nat) (hj : u ≤ j) (endpt : j < b^(k+1)) :
      digits b (x j) = digits b (b^(k+1))+digits b (x j-b^(k+1)) :=
    state8 hb (above j hj (by omega)) (miss j (by omega) (by omega))
  obtain ⟨seg,tag⟩ := WidePrice.strip hb' (run.restrict (by omega : s ≤ u) (Nat.le_refl _))
    (phase.restrict (by omega) (Nat.le_refl _)) (by omega : T ≤ u) (by omega) above clock space
  have finish : b^(k+1)-T = (b-8)*b^k := by omega
  rw [price8 hb (show T = 8*b^k from rfl),finish] at seg tag
  have newLabel := src.rot k (by omega) T (Nat.dvd_mul_left _ _) p ok
  have first : 20*drop T (b^(k+1)) x (u-T) ≤ b^(k+1) := by
    rw [drop_eval _ _ (by omega : T ≤ u)]
    omega
  have inside (t : Nat) (ht : u-T ≤ t) (ht' : t ≤ (b-8)*b^k) :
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

theorem Input.seven (src : Input b g K d allow) (room : Room b (k+1) K)
    (pass : Pass b k g allow) (last : Terminal b g allow k)
    (window : Window b (k+1) L) (word : Word b (k+1) g 7 L allow x)
    (force : Force b (k+1) g 7 allow)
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
  refine src.after7 room pass last hu fresh (word.ordinary (Nat.le_refl _) below) ok
    (phase.restrict (Nat.zero_le _) (Nat.le_refl _)) ?_
  intro j hj hj'
  by_cases e : j = b^(k+1)
  · subst j
    omega
  exact below j hj (by omega)

end Classification.General.PreShort

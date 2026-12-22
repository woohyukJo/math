import Classification.Six.Sort.Carry

namespace Classification.Six.Sort
open Clock

/-- On the last suffix, use the number of remaining transitions as an
    upper bound. A nonnegative input loses at least two units. From a
    negative input the new value is at most the digit sum of the new
    remaining time, less d. -/
theorem negative {h d : Nat} {f : Nat → Nat} {w : Nat → Int}
    (s : Scale h f) (g : ∀ i<6^h, Carry h f d i (w i))
    (step : ∀ i, i+1<6^h → w (i+1)=jump h d i (w i)) :
    w (6^h-1)<0 := by
  have hh := s.big
  obtain ⟨a,b,small,room,_⟩ := ample s
  let start := 6^h-6^(h/5)
  have next (i : Nat) (lo : start≤i) (hi : i+1<6^h)
      (old : w i+(i:Int)+1≤(6^h:Nat)) :
      w (i+1)+(i+1:Nat)+1≤(6^h:Nat) ∧
      (w (i+1)+(i+1:Nat)+1=(6^h:Nat) → d=0) := by
    have maxHeight := ((g i (by omega)).bound s).1
    have cost (j : Nat) (r : j<6^h) :
        R.s (6^h-1-j)+R.s j=5*h := R.complement h j r
    rw [step i hi,jump,trial]
    split
    · have q := cost i (by omega)
      have : R.s (6^h-1-i)≤5*(h/5) :=
        R.lowDigits (h/5) _ (by change _<6^(h/5);unfold start at lo;omega)
      have : R.s (w i).toNat≤5*(h/5) :=
        R.lowDigits (h/5) _ (by change _<6^(h/5);omega)
      omega
    have q := cost (i+1) hi
    have := R.s_self (6^h-1-(i+1))
    change w i+(5*h:Nat)+1-R.s (-1-w i).toNat-R.s (i+1)-d+(i+1:Nat)+1≤(6^h:Nat) ∧
      (w i+(5*h:Nat)+1-R.s (-1-w i).toNat-R.s (i+1)-d+(i+1:Nat)+1=(6^h:Nat) → d=0)
    omega
  have bound (i : Nat) (lo : start≤i) (hi : i<6^h) : w i+(i:Int)+1≤(6^h:Nat) := by
    induction i with
    | zero =>
      have := ((g 0 hi).bound s).1
      omega
    | succ i ih =>
      by_cases first : start=i+1
      · have := ((g (i+1) hi).bound s).1
        unfold start at first
        omega
      exact (next i (by omega) hi (ih (by omega) (by omega))).1
  have late : start≤6^h-2 := by unfold start;omega
  have endRow := next _ late (by omega) (bound _ late (by omega))
  rw [show 6^h-2+1=6^h-1 by omega] at endRow
  have tag := (g (6^h-1) (by omega)).tag
  have even : 2 ∣ 6^h := Nat.dvd_trans (by decide : 2 ∣ 6^1) (Nat.pow_dvd_pow 6 (by omega))
  have := power h
  unfold sign side at tag
  split at tag <;> omega

end Classification.Six.Sort

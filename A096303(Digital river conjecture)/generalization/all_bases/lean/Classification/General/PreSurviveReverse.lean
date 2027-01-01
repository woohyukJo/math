import Classification.General.PreSurvivePivot

/-!
An intermediate reverse deficit is O_b(K), uniformly in the remaining
clock. If it were too large, the reverse portion could be completed
by jumping to a fixed all-(b-1) word with large digit sum. This would
violate the bound at clock zero.
-/
namespace Classification.General.PreSurvive

variable {b K lo hi Y : Nat} {g : Int} {f : Nat → Nat}

/-- A large constant state admitted by every remaining reverse step. -/
theorem plateau (hb : 128 ≤ b) (large : b^2 ≤ K) :
    ∃ M : Nat, 16*b*K ≤ M ∧ M < b^3*K ∧
      ∀ j < K, digits b j + b ≤ digits b M := by
  have base : 2 ≤ b := by omega
  obtain ⟨n,_,low,high⟩ := scaled_power_window base
    (by decide : 0 < 1) (by rwa [Nat.one_mul] : 1*b^2 ≤ K)
  rw [Nat.one_mul] at low high
  have pos : 0 < b^(n+3) := Nat.pow_pos (by omega)
  refine ⟨b^(n+3)-1,?_,?_,?_⟩
  · have room : 16*b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have le := Nat.mul_lt_mul_of_le_of_lt room high (by omega)
    rw [← Nat.pow_add,show 2+(n+1)=n+3 by omega] at le
    omega
  · have le := Nat.mul_le_mul_left (b^3) low
    rw [← Nat.pow_add,Nat.add_comm] at le
    omega
  intro j small
  have cost := digits_power_bound base (Nat.lt_trans small high)
  have := digits_complement base (n+3) 0 pos
  rw [Nat.sub_zero,digits_zero,Nat.mul_add] at this
  rw [Nat.mul_succ] at cost
  omega

/-- Stop a reverse comparison at any clock on the way to Y. -/
theorem prefix_height (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ g)
    (cap : g ≤ b) (large : b^2 ≤ K) (init : f lo ≤ K+b)
    (span : lo ≤ hi) (stop : hi ≤ Y) (len : Y-lo ≤ K)
    (steps : ∀ t, lo ≤ t → t < hi → (f (t+1):Int) ≤ Chart.positive b (-g) (Y-1-t) (f t)) :
    f hi < (b^3+2)*K := by
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨M,big,low,mass⟩ := plateau hb large
  have plenty : b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul] at high
  let F (t : Nat) := if t ≤ hi then f t else M
  have step (t : Nat) (l : lo ≤ t) (u : t < Y) :
      (F (t+1):Int) ≤ Chart.positive b (-g) (Y-1-t) (F t) := by
    by_cases first : t < hi
    · rw [show F (t+1)=f (t+1) from if_pos first,
        show F t=f t from if_pos (Nat.le_of_lt first)]
      exact steps t l first
    rw [show F (t+1)=M from if_neg (by omega),Chart.positive]
    by_cases boundary : t = hi
    · subst t
      rw [show F hi=f hi from if_pos (Nat.le_refl _)]
      have := digits_le_value (by omega : 2 ≤ b) (Y-1-hi)
      omega
    rw [show F t=M from if_neg (by omega)]
    have := mass (Y-1-t) (by omega)
    omega
  have last := WideReverse.bound (f:=F) (lo:=lo) hb cost large
    (by rwa [show F lo=f lo from if_pos span]) (Nat.le_trans span stop) len step
  unfold F at last
  split at last
  · rename_i le
    rw [show Y=hi by omega] at last
    omega
  omega

end Classification.General.PreSurvive

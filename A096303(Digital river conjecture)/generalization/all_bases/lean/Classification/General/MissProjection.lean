import Classification.General.CutGap

/-!
Projection for a near miss. A portion can end strictly below its
target. The cut is allowed at either of the last two cell boundaries,
and the entry may occur after the beginning of that cell.
-/
namespace Classification.General.CutGap

open Projection Matched Launch

variable {b h k i lo hi t j K U L I M : Nat} {a d p : Int} {x : Nat → Nat}
  {allow : Int → Prop}

structure Lane (b h : Nat) (a : Int) (allow : Int → Prop) (lo hi : Nat)
    (x : Nat → Nat) (p : Int) : Prop where
  order : lo ≤ hi
  small : x lo ≤ square h
  exact : ExactPortion b a lo hi x
  ok : allow p
  phase : PortionPhase b a lo hi x p
  upper : ∀ i, lo ≤ i → i ≤ hi → x i < b^h

theorem Lane.top (path : Lane b h a allow lo hi x p) :
    BeforeTop b a (b^h) lo hi x :=
  ⟨path.exact,fun i l u => path.upper i l (Nat.le_of_lt u)⟩

theorem Lane.free (path : Lane b h a allow lo hi x p) :
    Free b h a allow (fun t => (x t : Int)) lo hi := by
  refine ⟨fun t l u => Int.ofNat_lt.mpr (path.upper t l u),
    fun t l u => ⟨p,path.ok,path.phase t l u⟩,?_⟩
  intro t l u
  simpa only [Chart.raw,Int.ofNat_nonneg,if_true,Int.toNat_ofNat] using
    path.exact t l u

theorem Lane.no_cross (path : Lane b (k+1) a allow lo hi x p)
    (ready : WaitLevel.Ready b a k) (hj : 1 ≤ j) (small : j < b)
    (toCut : j*b^k ≤ hi) (miss : ¬ WaitLevel.Close b (j*b^k) k (x (j*b^k)))
    (low : lo ≤ t) (near : j*b^k ≤ t+b^k) (last : t ≤ j*b^k) :
    x t < j*b^k := by
  apply Nat.lt_of_not_ge
  intro high
  apply miss
  refine (ready.simple (X:=fun i => (x i : Int)) hj small (Nat.le_refl k) near
    (Int.ofNat_le.mpr high) last ?_).2
  intro r hr lr _
  have eq := path.exact r (by omega) (by omega)
  exact ⟨Int.ofNat_lt.mpr (path.upper r (by omega) (by omega)),
    by simp only [Int.toNat_ofNat]; rw [eq,Chart.positive]; exact Int.le_refl _⟩

/-- The same prefix is removed in space and time. The final deficit
is exactly preserved, including for a crossing after the left edge. -/
theorem Lane.project (path : Lane b (k+1) a allow lo hi x p)
    (cfg : Control b (k-1) K a d allow) (hk : 1 ≤ k)
    (idx : 1 ≤ j) (small : j < b) (toCut : j*b^k+b^k ≤ hi)
    (past : lo ≤ j*b^k+b^k) (above : j*b^k ≤ x (j*b^k+b^k))
    (inside : ∀ i, lo ≤ i → j*b^k ≤ i → i ≤ j*b^k+b^k → x i < j*b^k+b^k) :
    ∃ l z y, Lane b k a allow l (b^k) y z ∧ y (b^k)+j*b^k = x (j*b^k+b^k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  change Control b r K a d allow at cfg
  let B := j*b^(r+1)
  let E := B+b^(r+1)
  let S := max lo B
  have step : (b-1)*(r+2)+a.toNat ≤ square (r+1) := by
    have := Nat.le_trans (budget_ge _ _ _ _ _) cfg.reserve
    unfold Matched.jump at this
    omega
  have start : x S ≤ B+square (r+1) := by
    by_cases early : lo ≤ B
    · have := (cfg.grid path.top path.ok path.phase path.small j small B early
        (by unfold B; omega) (Nat.le_refl _)).2 idx
      rwa [show S=B by exact Nat.max_eq_right early]
    rw [show S=lo by exact Nat.max_eq_left (by omega)]
    have big : b^(r+1) ≤ B := Nat.le_mul_of_pos_left _ idx
    have tiny := cfg.fit
    have init : x lo ≤ square (r+2) := path.small
    omega
  have hb := cfg.base
  obtain ⟨v,fromS,stop,entry,over⟩ := path.top.excess_start hb (Nat.le_max_left lo B)
    (by change S ≤ E; unfold S E B; omega) toCut start step above
  have lower : B ≤ v := Nat.le_trans (Nat.le_max_right _ _) fromS
  have smallX : ∀ t, v ≤ t → t ≤ E → x t < E :=
    fun t l u => inside t (by omega) (by omega) u
  have sub := (path.exact.restrict (by omega : lo ≤ v) toCut).matched hb
    (L:=B) (d:=j) (h:=r+1) rfl lower (Nat.le_refl _) over
    (fun t l u => smallX t l (Nat.le_of_lt u))
  have phase := (path.phase.restrict (by omega : lo ≤ v) toCut).matched lower
    (Nat.le_add_right _ _) over
  rw [Nat.add_sub_cancel_left] at sub phase
  have div : b^r ∣ B := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ _)) _
  refine ⟨v-B,(2:Int)^B*p,cut B x,⟨by omega,?_,sub,cfg.rotates B div p path.ok,phase,?_⟩,?_⟩
  · rw [cut,Nat.add_sub_of_le lower]
    omega
  · intro i l u
    have := smallX (B+i) (by omega) (Nat.add_le_add_left u B)
    unfold E at this
    have := Nat.pow_pos (n := r+1) (by have := cfg.base; omega : 0 < b)
    unfold cut
    omega
  rw [cut,Nat.sub_add_cancel above]

/-- If the input reaches the window of the last pivot on time, one
ordinary launch contradicts a miss of the whole power. -/
theorem Lane.previous_miss (path : Lane b (k+1) a allow lo (b^(k+1)) x p)
    (kit : Kit b k I M a allow) (start : lo ≤ pivot b k) :
    ¬ WaitLevel.Close b (pivot b k) k (x (pivot b k)) := by
  intro close
  have hb := kit.base
  have full := Projection.width (by omega : 2 ≤ b) k
  have order : WaitLevel.Exact b (pivot b k) k :=
    WaitLevel.Exact.simple (by omega : 1 ≤ b-1) (by omega)
  have cell : Cell b (k+1) k k (pivot b k) (pivot b k) :=
    ⟨order.dvd,.inr order,Nat.le_refl _⟩
  have boost : Boost b a (coefficient b a (pivot b k) (pivot b k)) := by
    unfold Boost coefficient; omega
  obtain ⟨i,last,hit⟩ := kit.land cell path.free boost start (Nat.le_of_eq full) (.inl close)
  rw [full] at hit
  exact Int.not_le.mpr (path.free.top _ (by omega) (by omega)) hit

end Classification.General.CutGap

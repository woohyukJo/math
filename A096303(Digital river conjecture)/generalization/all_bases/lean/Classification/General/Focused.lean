import Classification.General.RecordCaps

/-!
Extract time windows of nearly constant mass ratio from actual running
records. Inside each image there is a whole spatial cell of comparable
order and bounded coefficient. The jump floor is small on this cell.
-/
namespace Classification.General

open CoarseExtremal ExtremalCell CellPrice Mass AlignedPrice

variable {b n i s h k u D V P Q level a : Nat} {A : Int} {z : Weight}
  {H : Nat → Nat} {y : Nat → Nat → Nat}

/-- The start s of a time cell is i*b^h. Its image contains [u,u+b^k].
At stage t all t initial digits are available and jumps are smaller
than 1/(t+1) of that spatial cell. -/
structure Focus (b : Nat) (A : Int) (z : Weight) (H : Nat) (f : Nat → Nat)
    (D V t s h i u k : Nat) : Prop where
  aligned : s = i*b^h
  core : Core b i h H (f s) (f (s+b^h)) D V A z u k
  depth : t ≤ k
  jump : (t+1)*(crossingFloor b H A+1) < b^k

/-- The desired conclusion, uniform in the position of a time cell. -/
def FocusAt (b : Nat) (A : Int) (z : Weight) (H : Nat → Nat) (y : Nat → Nat → Nat)
    (P Q D V t res n : Nat) : Prop :=
  ∀ s h : Nat, res + h = H n → b^h ∣ s → s+b^h ≤ b^(H n) →
    P * increment z b (H n) s h <
      Q * (cumulative z b (H n) (y n (s+b^h)) - cumulative z b (H n) (y n s)) →
    ∃ i u k, Focus b A z (H n) (y n) D V t s h i u k

theorem Realized.focus_at (move : Realized b A H y) (hb : 3 ≤ b) (hz : z.Valid)
    (R : Records b H y) (claim : Concentrated b A z P Q D V) (t res : Nat) :
    ∃ n₀, ∀ n ≥ n₀, FocusAt b A z H y P Q D V t res n := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨h₀,bound⟩ := claim res
  obtain ⟨h₁,room⟩ := crossing_room hb2 (↑(A.toNat+1 : Nat)) (t+1) res D
  obtain ⟨n₀,deep⟩ := R.deep (res+D+t+h₀+h₁)
  refine ⟨n₀,?_⟩
  intro n hn s h eq hs top high
  have nlarge := deep n hn
  obtain ⟨i,hi⟩ := hs
  rw [Nat.mul_comm] at hi
  subst s
  have rise : y n (i*b^h) < y n (i*b^h+b^h) := by
    apply Nat.lt_of_not_ge
    intro le
    have up := cumulative_mono hz (by omega : 0 < b) le
      (R.bounded n _ (Nat.le_trans (Nat.le_add_right _ _) top))
    rw [Nat.sub_eq_zero_of_le up,Nat.mul_zero] at high
    omega
  have c := bound h (by omega) i (y n (i*b^h)) (y n (i*b^h+b^h))
  rw [eq] at c
  obtain ⟨u,k,core⟩ := c top rise (R.bounded n _ top) (move n i h top rise) high
  have close := core.depth
  refine ⟨i,u,k,rfl,core,by omega,?_⟩
  have jmp := (room h (by omega)).2
  rw [eq,crossingFloor,Int.toNat_ofNat,← Nat.add_assoc] at jmp
  exact Nat.lt_of_lt_of_le jmp (Nat.pow_le_pow_right (by omega) (by omega))

private theorem eventual_below {P : Nat → Nat → Prop} (all : ∀ d, ∃ N, ∀ n ≥ N, P d n)
    (D : Nat) : ∃ N, ∀ n ≥ N, ∀ d ≤ D, P d n := by
  induction D with
  | zero =>
    obtain ⟨N,ok⟩ := all 0
    exact ⟨N,fun n hn d le => by rw [show d = 0 by omega]; exact ok n hn⟩
  | succ D ih =>
    obtain ⟨N,early⟩ := ih
    obtain ⟨M,late⟩ := all (D+1)
    refine ⟨N+M,?_⟩
    intro n hn d hd
    rcases Nat.lt_or_eq_of_le hd with lt|rfl
    · exact early n (by omega) d (by omega)
    · exact late n (by omega)

/-- Every fixed aligned time interval with repeatedly large ratio
admits a diagonal of genuine physical subcells. Caps at the finest
resolution are not an assumption of this theorem. -/
theorem Realized.focused (move : Realized b A H y) (hb : 3 ≤ b) (hz : z.Valid)
    (R : Records b H y) (ha : a < b^level) (hp : 0 < P)
    (high : OftenHigh (R.grids hz) P Q level a) :
    ∃ (M D V : Nat) (p : Nat → Pick), 0 < D ∧ 0 < V ∧
      Diagonal (R.grids hz) M P Q level a p ∧
      ∀ t, ∃ i u k, Focus b A z (H (p t).sample) (y (p t).sample)
        D V t (p t).start (p t).height i u k := by
  obtain ⟨M,caps⟩ := move.caps hb hz R
  obtain ⟨D,V,hd,hv,claim⟩ := concentrated hb hz A hp Q
  let more := fun t n => ∀ d ≤ resolution M level t, FocusAt b A z H y P Q D V t d n
  have later : ∀ t, ∃ N, ∀ n ≥ N, more t n :=
    fun t => eventual_below (move.focus_at hb hz R claim t) (resolution M level t)
  obtain ⟨p,diag,extra⟩ := extract_with (G:=R.grids hz) later R.deep caps.fixed (fun _ => ha) high
  refine ⟨M,D,V,p,hd,hv,diag,?_⟩
  intro t
  have sel := diag.selected t
  have enough : t+(H (p t).sample-resolution M level t) ≤ (p t).height := sel.remaining
  have le : (p t).height ≤ H (p t).sample := sel.inside.cell.level
  exact extra t (H (p t).sample-(p t).height) (by omega) _ _
    (by omega) sel.inside.cell.aligned sel.inside.cell.last sel.high

end Classification.General

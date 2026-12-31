import Classification.General.WidePrice

/-!
Coordinate changes used between consecutive powers in the wide case.
An output may overshoot. Each digit identity is used only at an input.
-/
namespace Classification.General.WidePrice

open Matched Projection

variable {b k T Y lo hi : Nat} {a p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem crossing (order : lo ≤ hi) (low : x lo < Y) (high : Y ≤ x hi) :
    ∃ s, lo < s ∧ s ≤ hi ∧ Y ≤ x s ∧ ∀ t, lo ≤ t → t < s → x t < Y := by
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    by_cases hit : ∃ j, lo ≤ j ∧ j < hi ∧ Y ≤ x j
    · obtain ⟨j,l,u,last⟩ := hit
      obtain ⟨s,ls,us,here,rest⟩ := ih j u l last
      exact ⟨s,ls,by omega,here,rest⟩
    have span : lo < hi := by
      by_cases eq : lo = hi
      · rw [eq] at low; omega
      omega
    exact ⟨hi,span,Nat.le_refl _,high,fun t lt ht =>
      Nat.lt_of_not_ge (fun h => hit ⟨t,lt,ht,h⟩)⟩

/-- Remove a time prefix that need not fill the remaining interval.
The no-carry formula for time is supplied separately. -/
theorem strip (hb : 2 ≤ b) (seg : ExactPortion b a lo hi x)
    (phase : PortionPhase b a lo hi x p)
    (start : T ≤ lo) (endtime : T ≤ hi) (above : ∀ t, lo ≤ t → t ≤ hi → Y ≤ x t)
    (clock : ∀ t, lo ≤ t → t < hi → digits b t = digits b T+digits b (t-T))
    (space : ∀ t, lo ≤ t → t < hi → digits b (x t) = digits b Y+digits b (x t-Y)) :
    ExactPortion b (coefficient b a T Y) (lo-T) (hi-T) (drop T Y x) ∧
    PortionPhase b (coefficient b a T Y) (lo-T) (hi-T) (drop T Y x) ((2:Int)^T*p) := by
  constructor
  · intro r l u
    have low : lo ≤ T+r := by omega
    have high : T+r < hi := by omega
    have pos := above _ low (Nat.le_of_lt high)
    have pos' := above (T+r+1) (by omega) high
    have eq := seg _ low high
    rw [Chart.positive,space _ low high,clock _ low high,Nat.add_sub_cancel_left] at eq
    rw [Chart.positive,coefficient,drop,drop,← Nat.add_assoc]
    omega
  intro r l u
  have low : lo ≤ T+r := by omega
  have high : T+r ≤ hi := by omega
  have h := normal_drop hb (Nat.le_add_right T r) (above _ low high) (phase _ low high)
  rwa [Nat.add_sub_cancel_left] at h

theorem digit_one (hb : 2 ≤ b) (k : Nat) : digits b (b^k) = 1 := by
  simpa only [Nat.one_mul] using
    (digits_shift hb 1 k).trans (digits_small hb 1 (by omega))

theorem add_head (hb : 2 ≤ b) (seg : ExactPortion b a lo hi x)
    (phase : PortionPhase b a lo hi x p)
    (carry : ∀ t, lo ≤ t → t < hi → Y+x t < b^(k+1)) (m : Nat)
    (val : Y = m*b^k) (hm : m < b) :
    ExactPortion b (a-m) lo hi (fun t => Y+x t) ∧
    PortionPhase b (a-m) lo hi (fun t => Y+x t) p := by
  subst Y
  constructor
  · intro t l u
    have add := digits_top (h:=k+1) (q:=m) (t:=x t) hb (by omega) (carry t l u)
    rw [Nat.add_sub_cancel] at add
    have eq := seg t l u
    dsimp only
    rw [Chart.positive,add]
    unfold Chart.positive at eq
    omega
  intro t l u
  have prev := phase t l u
  have h := digits_mod hb (m*b^k)
  rw [digits_shift hb,digits_small hb m hm] at h
  have same : Chart.phase (a-m) ⟨t,↑(m*b^k+x t)⟩ % ↑(b-1) =
      Chart.phase a ⟨t,↑(x t)⟩ % ↑(b-1) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show Chart.phase (a-m) ⟨t,↑(m*b^k+x t)⟩ - Chart.phase a ⟨t,↑(x t)⟩ =
        (↑(m*b^k : Nat) : Int)-m by simp only [Chart.phase]; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,h]
  unfold Chart.Normal at prev ⊢
  exact same.trans prev

end Classification.General.WidePrice

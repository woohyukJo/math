import Classification.General.UnitCompare

/-! Justification of the two shortcuts used by UnitEval.advance.
A reference word handles every normalized phase, so independent
restarts in the interior of a skipped cell are allowed. -/
namespace Classification.General.UnitEval

open PeakWord Matched

variable {b n lo hi j entry η : Nat} {a c p q ref : Int} {x : Nat → Nat}
  {phase : Nat → Int}

theorem extra (hb : 43 ≤ b) : b^4 + 2*(b-1) < b^5 := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 4)
  rw [Nat.pow_one] at h
  have := Nat.mul_le_mul_left (b^4) (by omega : 4 ≤ b)
  rw [Nat.pow_succ b 4]
  omega

theorem reference_run (hb : 43 ≤ b) (cost : ref ≤ 0)
    (refs : reference b ref = true) (le : c+η ≤ ref) (shift : η ≤ b-1)
    (order : lo ≤ hi) (stop : hi ≤ b^2)
    (seg : ExactPortion b c lo hi x) (tag : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b+η ∨ (lo=0 ∧ x lo ≤ start b+η)) :
    x hi < b^5 ∧ (hi=b^2 → x hi ≤ start b+η) := by
  have top := room hb
  have fit := extra hb
  by_cases cheap : c+η ≤ -↑(b-1 : Nat)
  · have h := (cheap_run hb cheap order seg init).1
    exact ⟨by omega,fun _ => h⟩
  let δ := (ref-c).toNat
  have eq : c+δ = ref := by unfold δ; omega
  have pos : 0 < (↑(b-1 : Nat) : Int) := by omega
  let u := (p%↑(b-1 : Nat)).toNat
  have rem : (↑u:Int) = p%↑(b-1 : Nat) := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by omega))
  have inside : u < b-1 := by
    have := Int.emod_lt_of_pos p pos
    omega
  have same : p%↑(b-1) = (↑u:Int)%↑(b-1) := by
    rw [rem,Int.emod_emod]
  have check := of_decide_eq_true
    (List.all_eq_true.mp refs u (List.mem_range.mpr inside))
  have span : floor b+(b-1) = start b := by unfold floor start; omega
  obtain ⟨up,endpt⟩ := cell_bound hb (by omega) eq order stop seg tag same
    (by omega) check (by omega)
  exact ⟨by omega,fun e => by have := endpt e; omega⟩

theorem one (hb : 43 ≤ b) (high : a ≤ 1) (price : ref ≤ 0) (refs : reference b ref = true)
    (hj : j < b^2) (shift : η ≤ b-1) (cost : c+η = cellCost b a j)
    (order : lo ≤ hi) (stop : hi ≤ b^2)
    (seg : ExactPortion b c lo hi x) (tag : PortionPhase b c lo hi x p)
    (same : p%↑(b-1) = phase j%↑(b-1))
    (init : x lo ≤ floor b+η ∨ (lo=0 ∧ x lo ≤ entry+η))
    (safe : advance b a ref phase j entry < b^4) :
    x hi < b^5 ∧ (hi=b^2 → x hi ≤ advance b a ref phase j entry+η) := by
  have larger := extra hb
  have space := room hb
  have base : 2 ≤ b := by omega
  unfold advance at safe ⊢
  split
  · rename_i endCell
    rw [cellCost_last base endCell.2 a] at cost
    have fit := endCell.1
    have low : c+η ≤ 1-2*↑(b-1 : Nat) := by omega
    obtain ⟨small,last⟩ := cheap_run hb (by omega : c+η ≤ -↑(b-1 : Nat))
      order seg (by omega)
    refine ⟨by omega,fun eq => last low ?_⟩
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
    rw [Nat.pow_one] at this
    omega
  split
  · rename_i skip
    exact reference_run hb price refs (cost.symm ▸ skip.2 : c+η ≤ ref) shift
      order stop seg tag (by have := skip.1; omega)
  rename_i direct
  rw [if_neg (by assumption),if_neg direct] at safe
  have cap : cellCost b a j ≤ 1 := by
    rw [cellCost_eq base hj]
    omega
  obtain ⟨up,last⟩ := cell_bound hb cap cost order stop seg tag same init
    (Nat.le_refl _) safe
  exact ⟨by omega,last⟩

end Classification.General.UnitEval

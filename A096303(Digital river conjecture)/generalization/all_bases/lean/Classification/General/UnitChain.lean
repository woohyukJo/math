import Classification.General.UnitSkip

/-! Assemble the verified short cells. A suffix may start at any
two-digit boundary, so the same proof also handles the later entries
in the order-seven calculation. -/
namespace Classification.General.UnitEval
open Matched PeakWord

variable {b n k j lo hi entry η first : Nat} {a c p ref : Int} {x y : Nat → Nat}
  {phase : Nat → Int}

theorem run (hb : 43 ≤ b) (beginAt : first ≤ b^2)
    (test : endHeight b a ref phase first ≤ floor b) :
    ∃ y : Nat → Nat, y first = start b ∧ y (b^2) ≤ floor b ∧
      ∀ j, first ≤ j → j < b^2 →
        y (j+1) = advance b a ref phase j (y j) ∧ y (j+1) < b^4 := by
  let step := advance b a ref phase
  let state : Nat → Nat := Nat.rec (start b) (fun i h => step (first+i) h)
  let y (j : Nat) := state (j-first)
  have startEq : y first = start b := by unfold y; rw [Nat.sub_self]; rfl
  have next (j : Nat) (le : first ≤ j) : y (j+1) = step j (y j) := by
    unfold y
    rw [show j+1-first = j-first+1 by omega]
    change step (first+(j-first)) _ = _
    rw [Nat.add_sub_of_le le]
  have upper : floor b < b^4 := by
    have := room hb
    unfold start floor at *
    omega
  have good (m : Nat) (bound : first ≤ m) (last : m ≤ b^2)
      (ok : walk (b^4) step (b^2-m) m (y m) ≤ floor b) :
      y (b^2) ≤ floor b ∧ ∀ j, m ≤ j → j < b^2 → y (j+1) < b^4 := by
    have aux (s i : Nat) (len : i+s=b^2) (low : first ≤ i)
        (checked : walk (b^4) step s i (y i) ≤ floor b) :
        y (b^2) ≤ floor b ∧ ∀ j, i ≤ j → j < b^2 → y j < b^4 := by
      induction s generalizing i with
      | zero =>
        rw [walk] at checked
        rw [show i=b^2 by omega] at checked
        exact ⟨checked,by intros; omega⟩
      | succ s ih =>
        rw [walk] at checked
        split at checked
        · rename_i live
          rw [← next i low] at checked
          obtain ⟨endpt,other⟩ := ih (i+1) (by omega) (by omega) checked
          refine ⟨endpt,?_⟩
          intro j l u
          by_cases here : j=i
          · rwa [here]
          exact other j (by omega) u
        omega
    obtain ⟨endpt,all⟩ := aux (b^2-m) m (by omega) bound ok
    refine ⟨endpt,?_⟩
    intro j l u
    by_cases fin : j+1=b^2
    · rw [fin]; omega
    exact all _ (by omega) (by omega)
  obtain ⟨endpt,safe⟩ := good first (Nat.le_refl _) beginAt (by rw [startEq]; exact test)
  exact ⟨y,startEq,endpt,fun j l u => ⟨next j l,safe j l u⟩⟩

theorem piece (hb : 43 ≤ b) (high : a ≤ 1) (price : ref ≤ 0) (refs : reference b ref = true)
    (hj : j < b^2) (shift : η ≤ b-1) (cost : c+η = a) (tags : CellPhases b p phase)
    (startAt : j*b^2 ≤ lo) (order : lo ≤ hi) (stop : hi ≤ (j+1)*b^2)
    (seg : ExactPortion b c lo hi x) (tag : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b+η ∨ (lo=j*b^2 ∧ x lo ≤ entry+η))
    (safe : advance b a ref phase j entry < b^4) :
    x hi < b^5 ∧ (hi=(j+1)*b^2 → x hi ≤ advance b a ref phase j entry+η) := by
  let T := j*b^2
  have base : 2 ≤ b := by omega
  rw [Nat.succ_mul] at stop ⊢
  have live : T ≤ hi := Nat.le_trans startAt order
  obtain ⟨path,norm⟩ := WidePrice.strip (T:=T) (Y:=0) base seg tag startAt live
    (fun _ _ _ => Nat.zero_le _) (fun t l u => digits_remove base (Nat.dvd_mul_left (b^2) j)
      (by omega) (by omega)) (fun _ _ _ => by simp [digits_zero])
  have eq : coefficient b c T 0+η = cellCost b a j := by
    rw [cellCost_eq base hj,coefficient,digits_zero]
    unfold T
    omega
  have h := one hb high price refs hj shift eq (by omega : lo-T ≤ hi-T) (by unfold T; omega)
    path norm (tags j (by omega)).symm (by rw [drop_eval _ _ startAt]; unfold T; omega) safe
  rw [drop_eval _ _ live,Nat.sub_zero] at h
  exact ⟨h.1,fun fin => h.2 (by unfold T; omega)⟩

theorem through (hb : 43 ≤ b) (high : a ≤ 1) (price : ref ≤ 0)
    (refs : reference b ref = true) (shift : η ≤ b-1) (cost : c+η = a)
    (tags : CellPhases b p phase)
    (firstOK : y first = start b)
    (next : ∀ j, first ≤ j → j < b^2 →
      y (j+1) = advance b a ref phase j (y j) ∧ y (j+1) < b^4)
    (length : first ≤ n) (top : n ≤ b^2)
    (startAt : first*b^2 ≤ lo) (order : lo ≤ hi) (stop : hi ≤ n*b^2)
    (seg : ExactPortion b c lo hi x) (tag : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b+η ∨ (lo=first*b^2 ∧ x lo ≤ start b+η)) :
    x hi < b^5 ∧ (hi=n*b^2 → x hi ≤ y n+η) := by
  induction n generalizing hi with
  | zero =>
    have zero : first=0 := by omega
    subst first
    rw [Nat.zero_mul] at stop
    have le : floor b ≤ start b := by unfold floor start; omega
    have := room hb
    have := extra hb
    rw [show hi=lo by omega,firstOK]
    exact ⟨by omega,by omega⟩
  | succ j ih =>
    by_cases eq : j+1=first
    · rw [eq] at stop ⊢
      have le : floor b ≤ start b := by unfold floor start; omega
      have := room hb
      have := extra hb
      rw [show hi=lo by omega,firstOK]
      exact ⟨by omega,by omega⟩
    have pos : 0 < b^2 := Nat.pow_pos (by omega)
    by_cases early : hi ≤ j*b^2
    · exact ⟨(ih (by omega) (by omega) order early seg tag).1,fun h => by rw [Nat.succ_mul] at h; omega⟩
    let t := max lo (j*b^2)
    have l : lo ≤ t := Nat.le_max_left _ _
    have u : t ≤ hi := by unfold t; omega
    have lower : j*b^2 ≤ t := Nat.le_max_right _ _
    have firstStep : x t ≤ floor b+η ∨ (t=j*b^2 ∧ x t ≤ y j+η) := by
      by_cases beginAt : lo ≤ j*b^2
      · rw [show t=j*b^2 from Nat.max_eq_right beginAt]
        exact .inr ⟨rfl,(ih (by omega) (by omega) beginAt (Nat.le_refl _) (seg.restrict (Nat.le_refl _) (by omega))
          (tag.restrict (Nat.le_refl _) (by omega))).2 rfl⟩
      left
      rw [show t=lo from Nat.max_eq_left (by omega)]
      have := Nat.mul_le_mul_right (b^2) (by omega : first ≤ j)
      omega
    obtain ⟨step,safe⟩ := next j (by omega) top
    rw [step] at safe ⊢
    exact piece hb high price refs top shift cost tags lower u stop
      (seg.restrict l (Nat.le_refl _)) (tag.restrict l (Nat.le_refl _)) firstStep safe

theorem result (hb : 43 ≤ b) (high : a ≤ 1) (price : ref ≤ 0)
    (refs : reference b ref = true) (shift : η ≤ b-1) (cost : c+η = a)
    (tags : CellPhases b p phase) (beginAt : first ≤ b^2)
    (test : endHeight b a ref phase first ≤ floor b)
    (startAt : first*b^2 ≤ lo) (order : lo ≤ hi) (stop : hi ≤ b^4)
    (seg : ExactPortion b c lo hi x) (tag : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b+η ∨ (lo=first*b^2 ∧ x lo ≤ start b+η)) :
    x hi < b^5 ∧ (hi=b^4 → x hi ≤ floor b+η) := by
  obtain ⟨y,beginning,last,next⟩ := run hb beginAt test
  have dim : b^2*b^2 = b^4 := (Nat.pow_add b 2 2).symm
  obtain ⟨up,endpt⟩ := through hb high price refs shift cost tags beginning next
    beginAt (Nat.le_refl _) startAt order (by rwa [dim]) seg tag init
  rw [dim] at endpt
  exact ⟨up,fun h => Nat.le_trans (endpt h) (Nat.add_le_add_right last _)⟩

end Classification.General.UnitEval

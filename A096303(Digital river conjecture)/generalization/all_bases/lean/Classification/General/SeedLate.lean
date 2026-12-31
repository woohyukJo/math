import Classification.General.SeedScan

/-!
After the early clock interval no new exact states have to be stored.
The remaining part of the first word uses a suffix comparison at d.
Every later four-digit clock block lowers the coefficient, regardless
of the number of time digits. The height bound is uniform in time.
-/
namespace Classification.General.SeedEval

open Matched UnitTurn UnitEval

variable {b k lo hi : Nat} {d p : Int} {x : Nat → Nat} {allow : Int → Prop}
  {J : Job} {pick : Nat}

def Late (b : Nat) (d p : Int) (k : Nat) :=
  ∀ {lo hi : Nat} {x : Nat → Nat}, k*b^2 ≤ lo → lo ≤ hi →
    (x lo ≤ floor b ∨ (lo=k*b^2 ∧ x lo ≤ start b)) →
    ExactPortion b d lo hi x → PortionPhase b d lo hi x p → x hi < b^5

theorem blocks (hb : 43 ≤ b) (ok : allow p)
    (rot : Rotates (b^4) allow)
    (word : Window b d allow 4 (floor b) (start b) (b^5))
    (bound : k ≤ b)
    (front : ∀ {lo hi : Nat} {x : Nat → Nat}, k*b^2 ≤ lo → lo ≤ hi → hi ≤ b^4 →
      (x lo ≤ floor b ∨ (lo=k*b^2 ∧ x lo ≤ start b)) →
      ExactPortion b d lo hi x → PortionPhase b d lo hi x p →
        x hi < b^5 ∧ (hi=b^4 → x hi ≤ floor b)) :
    Late b d p k := by
  intro lo hi x live order init seg tag
  have base : 2 ≤ b := by omega
  have pos : 0 < b^4 := Nat.pow_pos (by omega)
  have small : k*b^2 < b^4 := by
    have left := Nat.mul_le_mul_right (b^2) bound
    rw [← Nat.pow_succ',show (Nat.succ 2)=3 by decide] at left
    have : 2*b^3 < b^4 := WidePrice.double_lt (by omega) 3
    omega
  have st : floor b ≤ start b := Nat.mul_le_mul_left _ (by decide : 16 ≤ 17)
  suffices all : x hi < b^5 ∧ (b^4 ∣ hi → x hi ≤ start b) from all.1
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    by_cases first : hi ≤ b^4
    · obtain ⟨up,last⟩ := front live order first init seg tag
      refine ⟨up,?_⟩
      intro align
      by_cases zero : hi=0
      · rw [show hi=lo by omega]; omega
      have := Nat.le_of_dvd (by omega : 0 < hi) align
      exact Nat.le_trans (last (by omega)) st
    let T := b^4*((hi-1)/b^4)
    have div : b^4 ∣ T := Nat.dvd_mul_right _ _
    have slice : T < hi ∧ hi ≤ T+b^4 := by
      have := Nat.mul_div_le (hi-1) (b^4)
      have whole := Nat.mod_add_div (hi-1) (b^4)
      have tiny := Nat.mod_lt (hi-1) pos
      unfold T
      omega
    have large : b^4 ≤ T := next_block div (Nat.dvd_refl _) (by omega)
    let l := max lo T
    have enter : lo ≤ l := Nat.le_max_left _ _
    have left : T ≤ l := Nat.le_max_right _ _
    have endtime : l ≤ hi := by unfold l; omega
    have top : x l ≤ floor b ∨ (l=T ∧ x l ≤ start b) := by
      by_cases early : lo ≤ T
      · have prev := ih T slice.1 early (seg.restrict (Nat.le_refl _) (by omega))
          (tag.restrict (Nat.le_refl _) (by omega))
        rw [show l=T from Nat.max_eq_right early]
        exact .inr ⟨rfl,prev.2 div⟩
      rw [show l=lo from Nat.max_eq_left (by omega)]
      exact .inl (by omega)
    obtain ⟨path,norm⟩ := WidePrice.strip (T:=T) (Y:=0) base
      (seg.restrict enter (Nat.le_refl _)) (tag.restrict enter (Nat.le_refl _))
      left (Nat.le_of_lt slice.1) (fun _ _ _ => Nat.zero_le _)
      (fun t lt ut => digits_remove base div (by omega) (by omega))
      (fun _ _ _ => by simp [digits_zero])
    have cheap : coefficient b d T 0 ≤ d-1 := by
      have nz : digits b T ≠ 0 :=
        fun h => Nat.ne_of_gt (by omega : 0 < T) ((TerminatingLimit.digits_zero_iff base _).mp h)
      rw [coefficient,digits_zero]
      omega
    have out := word cheap (by omega : l-T ≤ hi-T) (by omega)
      (x:=drop T 0 x) (by rw [drop_eval _ _ left,Nat.sub_zero]; omega)
      path (rot T div p ok) norm
    rw [drop_eval _ _ (Nat.le_of_lt slice.1),Nat.sub_zero] at out
    refine ⟨out.1,?_⟩
    intro align
    have := Nat.le_of_dvd (by omega : 0 < hi-T) (Nat.dvd_sub align div)
    exact (out.2 (by omega)).1

theorem late (hb : 43 ≤ J.b) (cost : J.a+1 ≤ 1) (ok : allow p)
    (rot : Rotates (J.b^4) allow)
    (word : Window J.b (J.a+1) allow 4 (floor J.b) (start J.b) (J.b^5))
    (jobs : checked J = true) (tags : PeakWord.CellPhases J.b p (UnitEval.tags J pick))
    (bound : k ≤ J.b) (pass : upper J pick k = true) : Late J.b (J.a+1) p k := by
  obtain ⟨refs,_⟩ := Bool.and_eq_true_iff.mp jobs
  obtain ⟨low,check⟩ := Bool.and_eq_true_iff.mp refs
  have more := Nat.mul_le_mul_left J.b (by omega : 1 ≤ J.b)
  rw [Nat.mul_one,← Nat.pow_two] at more
  apply blocks hb ok rot word bound
  intro l h x enter order stop init seg norm
  exact result hb cost (of_decide_eq_true low) check (Nat.zero_le _) (by omega)
    tags (by omega : k ≤ J.b^2) (of_decide_eq_true pass)
    enter order stop seg norm (by simpa using init)

end Classification.General.SeedEval

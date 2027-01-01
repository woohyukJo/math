import Classification.General.PreUnitLiftLaw

/-!
Uniform lower bounds on the simple cuts of a successful launch.
A failure at one power prevents even half height at the next. Inside
one annulus the same argument on a single cell forces every cut
from the last one down to the first.
-/
namespace Classification.General.PreUnitLift
open PreUnitRecord
open PreTerminal (gap gap_mono)

variable {b L U k h u j n q N v : Nat} {a p : Int} {x : Nat → Nat} {allow : Int → Prop}

def Near (b U k q : Nat) (x : Nat → Nat) :=
  q*b^k ≤ x (q*b^k)+gap b U (k+2)

theorem deficit (stage : Stage b a allow L U k)
    (path : ExactPortion b a 0 j x) (ok : allow p) (tag : PortionPhase b a 0 j x p)
    (first : q*b^k ≤ j) (stop : j ≤ b^(k+1)) (span : j-q*b^k ≤ b^(u+1))
    (fits : q*b^k+16*b^u < b^(k+1))
    (behind : x (q*b^k)+gap b U k < q*b^k) : x j ≤ q*b^k+16*b^u := by
  have test (s : Nat) (ls : q*b^k ≤ s) (us : s ≤ j)
      (under : ∀ t, q*b^k ≤ t → t < s → x t < b^(k+1)) :=
    stage.deficit (q:=q) (n:=u) ⟨path.restrict (Nat.zero_le _) us,under⟩ ok
      (tag.restrict (Nat.zero_le _) us) ls ls (by omega) (by omega)
      (by rw [Nat.max_self]; exact behind)
  apply test j first (Nat.le_refl _)
  intro t lt ht
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨s,l,r,big,under⟩ := WidePrice.crossing lt (by omega) high
  have := test s (by omega) (by omega) under
  omega

theorem at_power (stage : Stage b a allow L U k)
    (path : ExactPortion b a 0 (b^(k+1)) x) (ok : allow p)
    (tag : PortionPhase b a 0 (b^(k+1)) x p)
    (high : b^(k+1) ≤ 2*x (b^(k+1))) : b^k ≤ x (b^k)+gap b U k := by
  apply Nat.le_of_not_gt
  intro behind
  have hb := stage.base
  have size := Nat.mul_le_mul_right (b^k) hb
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at size
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  have low := deficit (q:=1) (u:=k) stage path ok tag (by omega) (Nat.le_refl _)
    (Nat.sub_le _ _) (by omega) (by rwa [Nat.one_mul])
  omega

theorem prior (stage : Stage b a allow L U k)
    (path : ExactPortion b a 0 (b^(k+1)) x) (ok : allow p)
    (tag : PortionPhase b a 0 (b^(k+1)) x p) (lt : q < b)
    (last : Near b U k (q+1) x) : q*b^k ≤ x (q*b^k)+gap b U k := by
  apply Nat.le_of_not_gt
  intro behind
  have stop : (q+1)*b^k ≤ b^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ lt
  have size := stage.small
  have ample := stage.part
  have ord : q*b^k ≤ (q+1)*b^k := by rw [Nat.succ_mul]; omega
  have span : (q+1)*b^k-q*b^k ≤ b^(k-1+1) := by
    rw [Nat.succ_mul,Nat.sub_add_cancel stage.unit]
    omega
  have fits : q*b^k+16*b^(k-1) < b^(k+1) := by rw [Nat.succ_mul] at stop; omega
  have low := deficit stage (path.restrict (Nat.le_refl _) stop) ok
    (tag.restrict (Nat.le_refl _) stop) ord stop span fits behind
  unfold Near at last
  rw [Nat.succ_mul] at last low
  omega

theorem earlier (stage : Stage b a allow L U k)
    (path : ExactPortion b a 0 (b^(k+1)) x) (ok : allow p)
    (tag : PortionPhase b a 0 (b^(k+1)) x p) (lt : q ≤ n) (top : n ≤ b)
    (last : Near b U k n x) : Near b U k q x := by
  induction n with
  | zero => rwa [show q=0 by omega]
  | succ n ih =>
    by_cases same : q=n+1
    · rwa [same]
    have := prior stage path ok tag (by omega : n < b) last
    have := gap_mono b U (by omega : k ≤ k+2)
    exact ih (by omega) (by omega) (by unfold Near; omega)

/-- The order k+1 can exceed h by any amount. -/
theorem lower (all : ∀ n ≥ N, Stage b a allow L U n)
    (path : ExactPortion b a 0 (b^(k+1)) x) (ok : allow p)
    (tag : PortionPhase b a 0 (b^(k+1)) x p) (large : N ≤ h) (span : h < k)
    (high : b^(k+1) ≤ 2*x (b^(k+1))) : Near b U h b x := by
  induction k with
  | zero => omega
  | succ k ih =>
    have stage := all (k+1) (by omega)
    have near := at_power stage path ok tag high
    by_cases same : h=k
    · subst k
      unfold Near
      rw [← Nat.pow_succ',Nat.succ_eq_add_one]
      have := gap_mono b U (by omega : h+1 ≤ h+2)
      omega
    have size := stage.tiny
    have := gap_mono b U (by omega : k+1 ≤ k+1+2)
    have last := Nat.pow_le_pow_right (by have := stage.hb; omega : 0 < b)
      (by omega : k+1 ≤ k+1+1)
    exact ih (path.restrict (Nat.le_refl _) last) (tag.restrict (Nat.le_refl _) last)
      (by omega) (by omega)

/-- One path witnesses all d≤b at the requested order. No initial
size restriction is imposed on v. -/
theorem firm (all : ∀ n ≥ N, Stage b a allow L U n) (large : N ≤ h)
    (good : Success b a v) (label : Launch.Admissible b a allow 0 v) :
    ∃ x : Nat → Nat, x 0=v ∧ ExactPortion b a 0 (b^(h+1)) x ∧
      ∀ d ≤ b, Near b U h d x := by
  obtain ⟨j,hj,x,start,path,high⟩ := good (h+2)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  obtain ⟨p,ok,norm⟩ := label
  have stage := all h large
  have tag := path.phase stage.hb (p:=p) (by rwa [start])
  have full := lower all path ok tag large (by omega) high
  have le := Nat.pow_le_pow_right (by have := stage.hb; omega : 0 < b)
    (by omega : h+1 ≤ k+1)
  have seg := path.restrict (Nat.le_refl _) le
  exact ⟨x,start,seg,fun _ hd => earlier stage seg ok
    (tag.restrict (Nat.le_refl _) le) hd (Nat.le_refl _) full⟩

end Classification.General.PreUnitLift

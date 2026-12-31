import Classification.General.ExitEntry
import Classification.General.ExitTable

/-! Separate the checked terminal input from the comparison leading
up to the cut. No bound on the path after the cut is assumed. -/
namespace Classification.General.ExitEval

open Matched Launch

variable {b v n η η' g h s t I M N k : Nat} {r : Obstruction.Row}
  {a A : Int} {J : Job} {x : Nat → Int} {allow : Int → Prop}

theorem wins_decrease (small : η ≤ η') (pass : wins b a η' n v = true) :
    wins b a η n v = true := by
  induction n generalizing v with
  | zero => exact pass
  | succ u ih =>
    simp only [wins] at pass ⊢
    by_cases live : v < b^5
    · rw [if_pos live] at pass ⊢
      by_cases early : output b a u v < 0
      · rw [if_pos early] at pass ⊢
        simp only [success,decide_eq_true_eq] at pass ⊢
        omega
      rw [if_neg early] at pass ⊢
      exact ih pass
    rwa [if_neg live] at pass ⊢

def usable (r : Obstruction.Row) (g : Nat) (A : Int) (J : Job) :=
  decide (J.b=r.b ∧ J.x=r.x ∧ J.ell=r.ell ∧ J.groups=r.groups ∧ J.g=g ∧
    J.a ≤ A ∧ A ≤ J.a+J.lift)

def liftBy (J : Job) (A : Int) := (A-J.a).toNat

theorem inputs (use : usable r g A J = true) (pass : test J = true)
    (idx : Selected r g k) :
    A = J.a + ↑(liftBy J A) ∧ liftBy J A < r.b ∧
    Fits r J.a k (J.deficit k) ∧ wins r.b J.a (liftBy J A) (r.b^3) (J.deficit k) = true ∧
    (↑(r.b^3 : Nat) : Int)-1-J.deficit k = J.offset k := by
  obtain ⟨bEq,xEq,ellEq,groups,gEq,low,high⟩ := of_decide_eq_true use
  obtain ⟨cap,all⟩ := Bool.and_eq_true_iff.mp pass
  have bound := of_decide_eq_true cap
  obtain ⟨lt,eq⟩ := idx
  have check := List.all_eq_true.mp all k (List.mem_range.mpr (by rwa [ellEq]))
  rw [checkPhase,bEq,groups,gEq,if_pos eq,Bool.and_eq_true,decide_eq_true_eq,xEq] at check
  obtain ⟨⟨small,same⟩,valid⟩ := check
  have debt : (↑(r.b^3 : Nat) : Int)-1-J.deficit k = J.offset k := by
    rw [Job.deficit,bEq]
    omega
  have step : liftBy J A ≤ J.lift := by unfold liftBy; omega
  refine ⟨by unfold liftBy; omega,by omega,?_,wins_decrease step valid,debt⟩
  unfold Fits
  rwa [show (↑(r.b^3 : Nat)+J.a-2-J.deficit k) = J.offset k+J.a-1 by omega]

/-- This statement ends at s = b^h-b³. A signed lower comparison and
the recovery after a high carry have to supply this prefix. -/
def Prefix (r : Obstruction.Row) (g : Nat) (A : Int) (J : Job) (I M N : Nat) : Prop :=
  ∀ (h : Nat), N ≤ h → ∀ (s t i : Nat) (x : Nat → Int),
    s+r.b^3=r.b^h → t ≤ s → t ≤ I → 0 ≤ x t → (t ≤ 1 ∨ (M:Int) ≤ x t) →
    i%r.groups=g → Chart.Normal r.b A ⟨t,x t⟩ ↑(2^i*r.x : Nat) →
    (∀ j, t ≤ j → j ≤ s → x j < ↑(r.b^h : Nat)) →
    (∀ j, t ≤ j → j < s → 0 ≤ x j → x (j+1) = Chart.positive r.b A j (x j).toNat) →
      (x t < M ∧ ∃ j, t ≤ j ∧ j+1 < I ∧ 0 ≤ x j ∧ x (j+1) < 0) ∨
      ((∀ j, t ≤ j → j ≤ s → 0 ≤ x j) ∧
        (s:Int)+J.offset ((s+i)%r.ell) ≤ x s+liftBy J A)

def ByClock (b : Nat) (A : Int) (allow : Int → Prop) (I : Nat) :=
  ∃ M N, ∀ h ≥ N, EarlyAt b I M A allow h

theorem Prefix.early (pre : Prefix r g A J I M N) (hr : r ∈ Obstruction.rows)
    (use : usable r g A J = true) (pass : test J = true) :
    ByClock r.b A (Group r g) I := by
  have hb := (Obstruction.row_radix hr).1
  refine ⟨M,N+I+r.b^3+8,?_⟩
  rintro h level t x atStart pos height ⟨_,⟨i,idx,rfl⟩,normal⟩ below step
  have := pow_grows (by omega : 2 ≤ r.b) h
  let s := r.b^h-r.b^3
  have clock : s+r.b^3=r.b^h := Nat.sub_add_cancel (by omega)
  have live : t ≤ s := by omega
  rcases pre h (by omega) s t i x clock live atStart pos height idx normal
      (fun j l u => below j l (by omega)) (fun j l u => step j l (by omega)) with
    short | ⟨positive,lower⟩
  · exact short
  have deep : 8 ≤ h := by omega
  obtain ⟨price,shift,fit,valid,same⟩ := inputs use pass (selected hr deep clock idx)
  have miss : Miss r.b A (r.b^h) t x := ⟨below,step⟩
  rw [price] at miss normal
  exact (finish hr deep clock shift live miss positive normal fit valid (by rwa [same])).elim

theorem ByClock.early (time : 2 ≤ I) (h : ByClock b a allow I) : Launch.Early b a allow := by
  obtain ⟨M,N,bound⟩ := h
  exact ⟨I,M,N,time,bound⟩

end Classification.General.ExitEval

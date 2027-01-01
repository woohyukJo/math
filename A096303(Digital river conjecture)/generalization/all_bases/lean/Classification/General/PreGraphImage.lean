import Classification.General.PreGraphEdges

/-! A block of consecutive high cuts contributes an element of the corresponding image of the partial transfer map. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k l i j q d n t K L U N W M lo hi u v s H w T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

namespace Run
variable (run : Run b h g L allow lo hi x)
include run

theorem climb (top : k+2≤b) (cut : (k+2)*b^h≤hi)
    (all : ∀ i, 2≤i → i≤k+2 → ∃ a, High b h i lo x a) :
    ∃ a, High b h (k+2) lo x a ∧ (transfer b h g L allow).reach k a := by
  induction k with
  | zero =>
    obtain ⟨a,seen⟩ := all 2 (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨a,seen,run.marked cut (Nat.le_refl 2) top seen⟩
  | succ k ih =>
    rw [show k.succ+2=k+2+1 by omega] at top cut all ⊢
    have before := Nat.le_trans (Nat.mul_le_mul_right (b^h)
      (show k+2≤k+2+1 by omega)) cut
    obtain ⟨a,seen,prev⟩ := ih (by omega) before (fun i l r => all i l (by omega))
    obtain ⟨c,hit⟩ := all (k+2+1) (by omega) (Nat.le_refl _)
    exact ⟨c,hit,a,prev,run.next (by omega) top cut seen hit⟩

theorem drop (first : 2≤i) (top : i<b) (cut : (i+1)*b^h≤hi)
    (all : ∀ j, 2≤j → j≤i → ∃ a, High b h j lo x a)
    (low : Low b h (i+1) lo x) :
    ∃ a, High b h i lo x a ∧ (transfer b h g L allow).ends (i-2) a := by
  have left := Nat.mul_le_mul_right (b^h) (show i≤i+1 by omega)
  obtain ⟨a,seen,deep⟩ := run.climb (k:=i-2) (by omega)
    (by rw [Nat.sub_add_cancel first];omega) (fun j l r => all _ l (by omega))
  rw [Nat.sub_add_cancel first] at seen
  exact ⟨a,seen,deep,run.terminal first top cut seen low⟩

theorem first_low (left : 2≤i) (top : i<b) (cut : (i+1)*b^h≤hi)
    (high : ∃ a, High b h 2 lo x a) (low : Low b h (i+1) lo x) :
    ∃ j, 2≤j ∧ j≤i ∧ Low b h (j+1) lo x ∧ ∃ a,
      High b h j lo x a ∧ (transfer b h g L allow).ends (j-2) a := by
  have minimal : ∀ n≤i, Low b h (n+1) lo x → 2≤n →
      ∃ j, 2≤j ∧ j≤n ∧ Low b h (j+1) lo x ∧
        ∀ t, 2≤t → t≤j → ∃ a, High b h t lo x a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro le last lower
      by_cases prior : ∃ t, 2≤t ∧ t≤n ∧ Low b h t lo x
      · obtain ⟨t,l,r,bad⟩ := prior
        have lt : 2<t := by by_cases eq : t=2; subst t; exact (bad high).elim;omega
        obtain ⟨j,a,b,c,d⟩ := ih (t-1) (by omega) (by omega)
          (by rwa [Nat.sub_add_cancel (by omega : 1≤t)]) (by omega)
        exact ⟨j,a,by omega,c,d⟩
      exact ⟨n,lower,Nat.le_refl _,last,fun t l r => Classical.byContradiction
        (fun h => prior ⟨t,l,r,h⟩)⟩
  obtain ⟨j,l,r,a,all⟩ := minimal i (Nat.le_refl _) low left
  have before := Nat.le_trans (Nat.mul_le_mul_right (b^h) (by omega : j+1≤i+1)) cut
  exact ⟨j,l,r,a,run.drop l (by omega) before all a⟩
end Run

end Classification.General.PreFast.FastGraph

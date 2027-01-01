import Classification.General.PreUnitRecordTransfer

/-! Follow a record inside one order, then pass from the last cut
to the first cut of the next order. The signed rule is required
only on nonnegative inputs up to the requested deadline. -/
namespace Classification.General.PreUnitRecord
open PreTerminal

def Run (b : Nat) (a : Int) (lo hi : Nat) (f : Nat → Int) :=
  ∀ j, lo ≤ j → j < hi → 0 ≤ f j → f (j+1) = Chart.positive b a j (f j).toNat

variable {b k n q d L U N t : Nat} {a : Int} {allow : Int → Prop}
  {c : Mark} {P : Mark → Prop} {f : Nat → Int}

theorem Stage.live (h : Stage b a allow L U k) (pos : 1 ≤ q)
    (present : Record b a allow L U k c) (seen : Point b k q f t c) : 0 ≤ f t := by
  have miss := Nat.le_trans present.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have := h.tiny
  have := Nat.le_mul_of_pos_left (b^k) pos
  have := seen.2
  omega

namespace Fixed
variable (h : Fixed b a allow L U N P)
variable (stages : ∀ j ≥ N, Stage b a allow L U j)
include h stages

theorem chain (hk : N ≤ k) (pos : 1 ≤ q) (ord : q ≤ d) (top : d ≤ b)
    (pc : P c) (point : Point b k q f t c) (steps : Run b a t (d*b^k) f) :
    ∃ s y, t ≤ s ∧ s ≤ d*b^k ∧ P y ∧ Point b k d f s y ∧
      ∀ j, t ≤ j → j ≤ s → 0 ≤ f j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases same : q=d+1
    · rw [← same]
      have := point.1
      refine ⟨t,c,Nat.le_refl _,by omega,pc,point,?_⟩
      intro j l u
      rw [show j=t by omega]
      exact (stages k hk).live pos ((h.same k hk c).mp pc) point
    have small : d*b^k ≤ (d+1)*b^k := Nat.mul_le_mul_right _ (Nat.le_succ d)
    obtain ⟨s,z,ls,_,pz,old,live⟩ := ih (by omega) (by omega)
      (fun j l u => steps j l (Nat.lt_of_lt_of_le u small))
    obtain ⟨y,py,edge⟩ := (h.turn k hk).next z pz
    obtain ⟨v,left,right,seen,more⟩ := (stages k hk).follow
      ((h.same k hk z).mp pz) edge (by omega) top old
      (fun j l => steps j (Nat.le_trans ls l))
    refine ⟨v,y,by omega,right,py,seen,?_⟩
    intro j l u
    by_cases first : j ≤ s
    · exact live j l first
    exact more j (by omega) u

theorem reach (hk : N ≤ k) (kn : k ≤ n)
    (pos : 1 ≤ q) (hq : q ≤ b) (hd : 1 ≤ d) (top : d ≤ b)
    (ord : k=n → q ≤ d) (pc : P c) (point : Point b k q f t c)
    (steps : Run b a t (d*b^n) f) :
    ∃ s y, t ≤ s ∧ s ≤ d*b^n ∧ P y ∧ Point b n d f s y ∧
      ∀ j, t ≤ j → j ≤ s → 0 ≤ f j := by
  induction n generalizing d with
  | zero =>
    have same : k=0 := by omega
    subst k
    exact h.chain stages hk pos (ord rfl) top pc point steps
  | succ n ih =>
    by_cases same : k=n+1
    · subst k
      exact h.chain stages hk pos (ord rfl) top pc point steps
    have earlier : b*b^n ≤ d*b^(n+1) := by rw [← Nat.pow_succ']; exact Nat.le_mul_of_pos_left _ hd
    obtain ⟨s,z,ls,_,pz,old,live⟩ := ih (d:=b) (by omega) (by omega) (Nat.le_refl _)
      (fun _ => hq) (fun j l u => steps j l (Nat.lt_of_lt_of_le u earlier))
    have first : Point b (n+1) 1 f s z := by
      unfold Point
      rw [Nat.one_mul,Nat.pow_succ']
      exact old
    obtain ⟨v,y,left,right,py,seen,more⟩ := h.chain stages (by omega : N ≤ n+1)
      (Nat.le_refl _) hd top pz first (fun j l => steps j (Nat.le_trans ls l))
    refine ⟨v,y,by omega,right,py,seen,?_⟩
    intro j l u
    by_cases before : j ≤ s
    · exact live j l before
    exact more j (by omega) u

end Fixed
end Classification.General.PreUnitRecord

import Classification.General.PreUnitRecordChain

/-!
From a marked point to arbitrary later simple deadlines. A hit may
occur before its deadline. The remaining number of clocks and the
deficit at a miss are bounded already at the first fixed order. A
single affine estimate handles both cases, including the final cut b.
-/
namespace Classification.General.PreUnitRecord
open PreTerminal

variable {b n k q d L U N t : Nat} {a : Int} {allow : Int → Prop}
  {c : Mark} {P : Mark → Prop} {f : Nat → Int}

def cost (b n : Nat) (a : Int) := (b-1)*(n+1)+a.natAbs

theorem tail (hb : 2 ≤ b) (pos : 1 ≤ d) (top : d ≤ b)
    (point : Point b n d f t c) (steps : Run b a t (d*b^n) f)
    (room : c.lead*cost b n a+c.miss ≤ b^n) :
    ∀ j, t ≤ j → j ≤ d*b^n →
      0 ≤ f j ∧ (↑(d*b^n : Nat):Int) ≤ f j+↑((j-t)*cost b n a+c.miss : Nat) := by
  have high := Nat.le_mul_of_pos_left (b^n) pos
  have time := point.1
  have start := point.2
  have maxTime : d*b^n ≤ b^(n+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ top
  intro j l u
  have bound : (j-t)*cost b n a+c.miss ≤ b^n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (by omega : j-t ≤ c.lead)) _) room
  suffices (↑(d*b^n : Nat):Int) ≤ f j+↑((j-t)*cost b n a+c.miss : Nat) from ⟨by omega,this⟩
  clear bound
  induction j with
  | zero => rw [show 0=t by omega]; omega
  | succ j ih =>
    by_cases same : j+1=t
    · rw [same]; omega
    have last := ih (by omega) (by omega)
    have low : (j-t)*cost b n a+c.miss ≤ b^n :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (by omega : j-t ≤ c.lead)) _) room
    have now := steps j (by omega) u (by omega)
    have digit := digits_power_bound hb (by omega : j < b^(n+1))
    have charge : -a ≤ ↑a.natAbs := by simpa using Int.le_natAbs (a:=-a)
    rw [show j+1-t=(j-t)+1 by omega,Nat.succ_mul]
    unfold Chart.positive at now
    unfold cost at *
    omega

namespace Fixed
variable (h : Fixed b a allow L U N P)
variable (stages : ∀ j ≥ N, Stage b a allow L U j)
include h stages

theorem room : ∃ H ≥ N, ∀ n ≥ H, ∀ c, P c → c.lead*cost b n a+c.miss ≤ b^n := by
  have start := stages N (Nat.le_refl _)
  obtain ⟨T,fit⟩ := affine_pow start.hb (b^N*(b-1))
    (b^N*((b-1)+a.natAbs)+gap b U (N+1))
  refine ⟨T+N,by omega,?_⟩
  intro n hn y present
  obtain ⟨lead,_,miss⟩ := start.data ((h.same N (Nat.le_refl _) y).mp present)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt lead)) miss)
  unfold cost
  rw [Nat.mul_succ,Nat.add_assoc,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
  exact Nat.le_of_lt (fit _ (by omega))

theorem endpoints : ∃ H ≥ N, ∀ n ≥ H, ∀ {k q d t : Nat} {c : Mark} {f : Nat → Int},
    N ≤ k → k ≤ n → 1 ≤ q → q ≤ b → 1 ≤ d → d ≤ b → (k=n → q ≤ d) →
    P c → Point b k q f t c →
    (∀ j, t ≤ j → j < d*b^n → 0 ≤ f j → f (j+1)=Chart.positive b a j (f j).toNat) →
    (∀ j, t ≤ j → j ≤ d*b^n → 0 ≤ f j) ∧ (↑((d-1)*b^n : Nat):Int) ≤ f (d*b^n) := by
  obtain ⟨H,large,size⟩ := h.room stages
  refine ⟨H,large,?_⟩
  intro n hn k q d t c f hk kn pos hq hd top ord pc point steps
  obtain ⟨s,y,l,u,py,seen,live⟩ := h.reach stages hk kn pos hq hd top ord pc point steps
  have fit := size n hn y py
  have more := tail (stages k hk).hb hd top seen
    (fun j lj => steps j (Nat.le_trans l lj)) fit
  constructor
  · intro j lj uj
    by_cases old : j ≤ s
    · exact live j lj old
    exact (more j (by omega) uj).1
  have bound := (more _ u (Nat.le_refl _)).2
  rw [show d*b^n-s=y.lead by have := seen.1; omega] at bound
  have := Nat.le_mul_of_pos_left (b^n) hd
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end Fixed
end Classification.General.PreUnitRecord

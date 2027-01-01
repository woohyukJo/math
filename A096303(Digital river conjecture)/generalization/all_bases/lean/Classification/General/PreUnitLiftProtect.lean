import Classification.General.PreUnitLiftShift

/-! Start at the first admissible power. There Q is bounded by
2bCv, and retention protects the initial height v. At each later
power the preceding deadline provides height at least Q/b, so
the same retention estimate starts again at that boundary. -/
namespace Classification.General.PreUnitLift
open PreUnitRecord

variable {b m n v K L U C N M stop : Nat} {a : Int} {allow : Int → Prop} {f : Nat → Int}

def ratio (b C : Nat) := b*(C*2)

theorem reserve (hb : 2 ≤ b) (hc : 1 ≤ C) :
    b^(n+1)/ratio b C ≤ b^n := by
  have large : b ≤ ratio b C := Nat.le_mul_of_pos_right _ (by omega : 0 < C*2)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < ratio b C)
  apply Nat.le_trans (Nat.div_mul_le_self _ _)
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_left _ large

theorem start_reserve (hb : 2 ≤ b) (hc : 1 ≤ C) (pos : 1 ≤ v)
    (first : b^n < C*(v+1)) : b^(n+1)/ratio b C ≤ v := by
  have above : b ≤ ratio b C := Nat.le_mul_of_pos_right _ (by omega : 0 < C*2)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < ratio b C)
  apply Nat.le_trans (Nat.div_mul_le_self _ _)
  have le := Nat.mul_le_mul_left C (by omega : v+1 ≤ 2*v)
  rw [Nat.pow_succ',Nat.mul_comm v,ratio,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left b (Nat.le_trans (Nat.le_of_lt first) le)

theorem protect (stages : ∀ j ≥ N, Stage b a allow L U j)
    (keep : ∀ j ≥ M, Retain b a (ratio b C) j) (hc : 1 ≤ C) (room : m+2 ≤ b)
    (pos : 1 ≤ v) (enough : ∀ j, C*(v+1) ≤ b^j → N+M ≤ j)
    (ad : Launch.Admissible b (a+m) allow 0 v)
    (good : ∀ j, C*(v+1) ≤ b^j → Success b a (m*b^j+v))
    (init : f 0=v) (steps : Run b (a+m) 0 stop f) :
    ∀ n, C*(v+1) ≤ b^n → ∀ t, t ≤ stop → t ≤ b^(n+1) → 0 ≤ f t := by
  have hb := (stages N (Nat.le_refl _)).hb
  have lift := Nat.le_mul_of_pos_left (v+1) hc
  intro n
  induction n with
  | zero => rw [Nat.pow_zero]; omega
  | succ n ih =>
    intro large t u endtime
    have now := enough (n+1) large
    have part : Run b (a+m) 0 t f := fun j l h => steps j l (by omega)
    by_cases first : b^n < C*(v+1)
    · have room : v ≤ b^(n+1+1) := Nat.le_trans (by omega : v ≤ b^(n+1))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      exact (keep (n+1) (by omega) (by omega : a ≤ a+m) room
        (start_reserve hb hc pos first) (Nat.zero_le _) endtime (by omega) part _
        (Nat.zero_le t) (Nat.le_refl _)).1
    have prev : C*(v+1) ≤ b^n := by omega
    by_cases early : t ≤ b^(n+1)
    · exact ih prev t u early
    have old := enough n prev
    have cut : b*b^n = b^(n+1) := (Nat.pow_succ' (n:=n)).symm
    have high := protected_end stages (by omega : N ≤ n) (keep n (by omega))
      (by omega : m < b) (Nat.le_refl _) ad (good n prev) init
      (fun j l h => steps j l (by omega)) (fun j h => ih prev j (by omega) (by omega))
    rw [cut] at high
    have le := Nat.le_mul_of_pos_left (b^n) (by omega : 0 < b-m-1)
    have initial : (↑(b^n : Nat):Int) ≤ f (b^(n+1)) := by omega
    have width := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : n ≤ n+1+1)
    exact (keep (n+1) (by omega) (by omega : a ≤ a+m) width
      (reserve hb hc) (by omega) endtime initial
      (fun j _ => part j (Nat.zero_le _)) _ (by omega) (Nat.le_refl _)).1

/-- The excluded finite set depends on b, C and the unit-price
estimates, not on the lift m, clock multiplier d or power n. -/
theorem passage (stages : ∀ j ≥ N, Stage b a allow L U j) (hc : 1 ≤ C) :
    ∃ V : Nat, ∀ v ≥ V, ∀ {m : Nat}, m+2 ≤ b →
      Launch.Admissible b (a+m) allow 0 v →
      (∀ j, C*(v+1) ≤ b^j → Success b a (m*b^j+v)) →
      ∀ n d : Nat, m < d → d ≤ b → C*(v+1) ≤ b^n →
      ∀ f : Nat → Int, f 0=v → Run b (a+m) 0 (d*b^n) f →
      (↑((d-m-1)*b^n : Nat):Int) ≤ f (d*b^n) := by
  have hb := (stages N (Nat.le_refl _)).hb
  have positive : 0 < ratio b C := Nat.mul_pos (by omega) (by omega)
  obtain ⟨M,keep⟩ := retention hb a positive
  refine ⟨b^(N+M),?_⟩
  intro v large m room ad good n d pos top start f init steps
  have enough (j : Nat) (h : C*(v+1) ≤ b^j) : N+M ≤ j := by
    apply Nat.le_of_not_gt
    intro low
    have := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_lt low)
    have := Nat.le_mul_of_pos_left (v+1) hc
    omega
  have depth := enough n start
  have hv : 1 ≤ v := Nat.le_trans (Nat.pow_pos (by omega)) large
  have live := protect stages keep hc room hv enough ad good init steps n start
  have last : d*b^n ≤ b^(n+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ top
  exact protected_end stages (by omega) (keep n (by omega)) pos top ad (good n start)
    init steps (fun j u => live j u (Nat.le_trans u last))

end Classification.General.PreUnitLift

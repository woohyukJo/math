import Classification.General.CenterPhase

/-! The order used by the checker is exact below sixteen and truncated
at sixteen otherwise. The latter includes the initial center zero. -/
namespace Classification.General.Center
open WaitLevel Matched

def Anchor (b Z k : Nat) :=
  (3 ≤ k ∧ k < 16 ∧ Exact b Z k) ∨ (k=16 ∧ b^16 ∣ Z)

variable {b Z k t : Nat} {x y : Int} {J : Job}

theorem Anchor.lo (a : Anchor b Z k) : 3 ≤ k := by unfold Anchor at a; omega
theorem Anchor.hi (a : Anchor b Z k) : k ≤ 16 := by unfold Anchor at a; omega

theorem Anchor.dvd (a : Anchor b Z k) : b^k ∣ Z := by
  rcases a with ⟨_,_,e⟩|⟨rfl,e⟩
  · exact e.dvd
  exact e

theorem Anchor.cell (a : Anchor b Z k) : Q b ∣ Z :=
  Nat.dvd_trans (Nat.pow_dvd_pow _ a.lo) a.dvd

theorem Anchor.small (a : Anchor b Z k) (hb : 2 ≤ b) (low : beginAt b k ≤ (↑t-Z : Int))
    (before : t < Z) : ¬ b^16 ∣ Z := by
  rcases a with ⟨_,bound,e⟩|⟨rfl,_⟩
  · intro div
    obtain ⟨p,_,notdiv,eq⟩ := e
    have one : b^(k+1) ∣ p*b^k := eq ▸ Nat.dvd_trans (Nat.pow_dvd_pow _ bound) div
    rw [Nat.pow_succ'] at one
    exact notdiv (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by omega : 0 < b)) one)
  · rw [beginAt,if_pos rfl] at low; omega

theorem Anchor.cost (a : Anchor b Z k) (hb : 2 ≤ b) (pos : 0 ≤ x)
    (l : -↑(Q b) ≤ x-Z) (u : x-Z < Q b) :
    ↑(digits b Z)+sigma b k (x-Z) ≤ (digits b x.toNat : Int) ∧
      ((k=16 ∧ x-Z<0) ∨ ↑(digits b Z)+sigma b k (x-Z) = (digits b x.toNat : Int)) := by
  by_cases ge : (Z:Int) ≤ x
  · have d := digits_remove hb a.cell (by omega : Z ≤ x.toNat)
      (by omega : x.toNat < Z+Q b)
    rw [sigma_pos hb (by omega) u,show (x-Z).toNat=x.toNat-Z by omega]
    exact ⟨by omega,.inr (by omega)⟩
  rw [sigma_neg hb l (by omega),show (-1-(x-Z)).toNat=Z-1-x.toNat by omega]
  have inside : Q b ≤ b^k := Nat.pow_le_pow_right (by omega) a.lo
  by_cases top : k = 16
  · have align := a.dvd
    obtain ⟨m,le,order⟩ := Exact.of_dvd hb (by omega : 0 < Z) align
    have width := Nat.pow_le_pow_right (by omega : 0 < b) le
    have d := order.digits_before hb (by omega : x.toNat < Z) (by omega)
    have cost := Nat.mul_le_mul_left (b-1) le
    exact ⟨by omega,.inl ⟨top,by omega⟩⟩
  have order := (a.resolve_right (fun h => top h.1)).2.2
  have d := order.digits_before hb (by omega : x.toNat < Z) (by omega)
  exact ⟨by omega,.inr (by omega)⟩

theorem Anchor.step (a : Anchor J.b Z k) (hb : 2 ≤ J.b)
    (l : beginAt J.b k ≤ ↑t-Z) (u : (↑t-Z : Int) < V J.b)
    (pos : 0 ≤ x) (lo : -↑(Q J.b) ≤ x-Z) (hi : x-Z < Q J.b)
    (eq : y = Chart.positive J.b J.a t x.toNat) :
    Step J.b k J.a (↑t-Z) (x-Z) (y-Z) := by
  have clock : -↑(Q J.b) ≤ (↑t-Z : Int) := by
    have := splitQ J.b
    unfold beginAt at l
    split at l <;> omega
  have later : (↑t-Z : Int) < Q J.b := by have := splitQ J.b; omega
  obtain ⟨_,bad|time⟩ := a.cost hb (Int.ofNat_nonneg t) clock later
  · rw [beginAt,if_pos bad.1] at l
    omega
  rw [Int.toNat_ofNat] at time
  obtain ⟨state,mode⟩ := a.cost hb pos lo hi
  unfold Step rhs
  unfold Chart.positive at eq
  exact ⟨by omega,mode.imp_right (fun _ => by omega)⟩

end Classification.General.Center

import Classification.General.PreMeshCharge

/-!
A finite inequality at the first digit controls every higher order.
The right side charges the initial allowance as a full first-digit
cell. Thus even a carry at the last input needs no error estimate.
-/
namespace Classification.General.PreMesh
open Mass OrderedCharge

def saving (b q j u : Nat) :=
  let z := OrderedCharge.weight b
  b^j*(b-1)^u*before z b 1+(b-1)^j*b^u*before z b q <
    (b-1)^u*(b-1)^j*geom z b

variable {b u j q h n A i lo hi : Nat} {c p : Int} {r : Obstruction.Row}
    {D : Data} {f : Nat → Nat}

theorem paid (hb : 11 ≤ b) (pos : 0 < A) (test : Threshold b A j)
    (ok : saving b q j u) (k : Nat) :
    let z := OrderedCharge.weight b
    b^j*(b-1)^u*(before z b 1*(geom z b)^k)+
      (b-1)^j*b^u*(before z b q*(geom z b)^k) <
      b^j*(b-1)^u*kept z b A (k+1) := by
  let z := OrderedCharge.weight b
  have big : 0 < geom z b := geom_pos (valid (by omega)) (by omega)
  have keep := retained_mass hb pos test (k+1)
  dsimp only at keep
  have credit : (b-1)^j*(geom z b)^(k+1) ≤ b^j*kept z b A (k+1) := by
    have total : 0 < (geom z b)^(k+1) := Nat.pow_pos big
    have positive : 0 < reserve b := by
      by_cases zero : reserve b = 0
      · rw [zero,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at keep
        exact False.elim ((Nat.not_lt.mpr keep) total)
      omega
    apply Nat.le_of_mul_le_mul_left _ positive
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_add_right _ _) keep
  have estimate := Nat.mul_le_mul_left ((b-1)^u) credit
  unfold saving at ok
  dsimp only at ok ⊢
  have strict := Nat.mul_lt_mul_of_pos_right ok (Nat.pow_pos (n:=k) big)
  rw [Nat.add_mul,Nat.mul_assoc (_*_ ) (before _ _ 1),
    Nat.mul_assoc (_*_ ) (before _ _ q)] at strict
  refine Nat.lt_of_lt_of_le strict ?_
  rw [Nat.pow_succ' (n:=k)] at estimate
  exact Nat.le_trans (Nat.le_of_eq (by unfold z;ac_rfl))
    (Nat.le_trans estimate (Nat.le_of_eq (by ac_rfl)))

theorem budget (cert : Certificate r.b (cycle r) D)
    (hr : r ∈ Obstruction.rows) (test : Threshold r.b D.A j)
    (enough : saving r.b q j u) (cost : c+j ≤ (D.p:Int)+u)
    (high : 1 ≤ h) (room : q ≤ r.b)
    (span : lo ≤ hi) (byCut : hi ≤ q*r.b^(h-1)) (start : f lo+9*r.b ≤ r.b^h)
    (path : ExactPortion r.b c lo hi f) (ok : Matched.Group r i p)
    (phase : PortionPhase r.b c lo hi f p)
    (beforeTop : ∀ t, lo ≤ t → t < hi → f t < r.b^(h+1)) :
    f hi < r.b^(h+1) := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' high
  have hb := cert.base
  have base : 2 ≤ r.b := by omega
  have pos : 0 < r.b := by omega
  have clock : q*r.b^k ≤ r.b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ room
  have cut := Nat.le_trans byCut clock
  have left : f lo/r.b+D.M ≤ 1*r.b^k := by
    have raw := Nat.div_mul_le_self (f lo) r.b
    have shifts := cert.shifts
    rw [Nat.one_mul]
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.add_mul,← Nat.pow_succ,Nat.succ_eq_add_one]
    have := Nat.mul_le_mul_right r.b shifts.2
    omega
  have floor : 1*r.b^k ≤ r.b^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ pos
  obtain ⟨e,_,rfl⟩ := ok
  have charge := cert.prefix hr cost span cut path phase beforeTop
  let z := OrderedCharge.weight r.b
  have initial := Nat.le_trans (cert.start (e:=e) (lo:=lo) hr (Nat.le_trans left floor))
    (Nat.mul_le_mul_left _ (cumulative_mono cert.valid pos left floor))
  have final := cert.upper_end (e:=e) (hi:=hi) hit
  have duration := cumulative_mono cert.valid pos byCut clock
  rw [DigitBand.digit _ pos (by omega : 1 ≤ r.b) k] at initial
  rw [Nat.add_sub_cancel,DigitBand.digit _ pos room k] at duration
  have nonzero : 0 < D.A := by
    have left := cert.shifts
    have right := cert.offset
    have limit := cert.split
    split at limit <;> omega
  have sharp := Nat.mul_lt_mul_of_pos_left (paid hb nonzero test enough k) cert.units
  have alt := Nat.le_trans (Nat.mul_le_mul_left _ final)
    (Nat.le_trans charge (Nat.add_le_add (Nat.mul_le_mul_left _ initial)
      (Nat.mul_le_mul_left _ duration)))
  apply Nat.not_lt.mpr alt
  simp only [OrderedCharge.weight,Nat.mul_add] at sharp ⊢
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le sharp (Nat.le_of_eq (by ac_rfl)))

end Classification.General.PreMesh

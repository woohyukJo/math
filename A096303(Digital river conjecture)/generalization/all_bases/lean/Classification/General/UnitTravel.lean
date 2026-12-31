import Classification.General.UnitPrice

/-!
The time budget for a hit of b^(k+2) before b^(k+1)+b^k.
On the extra short cell subtract b^(k+1) from time, lowering the
coefficient by one. The same potential still applies. Giving up this
extra unit of discount keeps a single price for both intervals.
-/
namespace Classification.General.UnitPrice

open Mass OrderedCharge Matched

variable {b n k j lo hi e t : Nat} {c : Int} {r : Obstruction.Row}
  {D : OrderedCharge.Data} {f : Nat → Nat}

def extended (b k t : Nat) :=
  levelMass (weight b) b (k+1) (if t < b^(k+1) then t else t-b^(k+1))

theorem step (hr : r ∈ Obstruction.rows) (cert : Certificate r.b (cycle r) D)
    (cheap : c+j ≤ (D.p : Int)) (ht : t < r.b^(k+1)+r.b^k) (hx : f t < r.b^(k+2))
    (move : (f (t+1) : Int) = Chart.positive r.b c t (f t))
    (norm : Chart.Normal r.b c ⟨t,↑(f t)⟩ ↑(2^e*r.x : Nat)) :
    r.b^j * potential r D (k+1) e (t+1) (f (t+1)) ≤
      r.b^j * potential r D (k+1) e t (f t) + (r.b-1)^j*D.S*extended r.b k t := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) cert.base
  have ample : r.b^k ≤ r.b^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold extended
  split
  · exact cert.charge hr cheap (by assumption) hx move norm
  rename_i late
  let T := r.b^(k+1)
  have l : T ≤ t := by unfold T; omega
  have clock : t-T < T := by unfold T; omega
  have add := digits_remove hb (Nat.dvd_refl (r.b^(k+1))) l (by unfold T at *; omega)
  have one : digits r.b T = 1 := by
    simpa only [Nat.one_mul] using
      (digits_shift hb 1 (k+1)).trans (digits_small hb 1 (by omega))
  have atTime := normal_drop (x:=f) (Y:=0) hb l (Nat.zero_le _) norm
  have cost : coefficient r.b c T 0 = c-1 := by rw [coefficient,digits_zero,one]; omega
  rw [cost,drop_eval _ _ l,Nat.sub_zero,
    show (2:Int)^T*↑(2^e*r.x : Nat) = ↑(2^(T+e)*r.x : Nat) by
      rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^T),Int.natCast_pow,Int.ofNat_two]] at atTime
  have newMove : (f (t+1) : Int) = Chart.positive r.b (c-1) (t-T) (f t) := by
    unfold Chart.positive at move ⊢
    change digits r.b t = digits r.b T+digits r.b (t-T) at add
    omega
  have bound := cert.charge hr (by omega : c-1+j ≤ (D.p : Int)) clock hx newMove atTime
  dsimp only [OrderedCharge.potential,phaseAt] at bound ⊢
  rw [show t-T+1+(T+e)=t+1+e by omega,show t-T+(T+e)=t+e by omega] at bound
  exact bound

theorem budget (hb : 2 ≤ b) (k : Nat) :
    sumLevels (extended b k) (b^(k+1)+b^k) =
      (geom (weight b) b)^(k+1)+b^(b-1)*(geom (weight b) b)^k := by
  let z := weight b
  have left : sumLevels (extended b k) (b^(k+1)) = (geom z b)^(k+1) := by
    rw [← levelMass_total hb (valid hb)]
    apply sumLevels_congr
    intro i hi
    rw [extended,if_pos hi]
  have right : sumLevels (fun t => extended b k (b^(k+1)+t)) (b^k) =
      b^(b-1)*(geom z b)^k := by
    rw [← levelMass_total hb (valid hb),← sumLevels_mul]
    apply sumLevels_congr
    intro i hi
    rw [extended,if_neg (by omega : ¬ b^(k+1)+i < b^(k+1)),Nat.add_sub_cancel_left,
      levelMass_scale hb (weight b) hi 1,Nat.pow_one,Nat.mul_comm]
    rfl
  rw [sumLevels_split,left,right]

theorem travel (hr : r ∈ Obstruction.rows) (cert : Certificate r.b (cycle r) D)
    (cheap : c+j ≤ (D.p : Int)) (order : lo ≤ hi) (stop : hi ≤ r.b^(k+1)+r.b^k)
    (seg : BeforeTop r.b c (r.b^(k+2)) lo hi f)
    (phase : PortionPhase r.b c lo hi f ↑(2^e*r.x : Nat)) :
    let z := weight r.b
    r.b^j * potential r D (k+1) e hi (f hi) ≤
      r.b^j * potential r D (k+1) e lo (f lo) +
      (r.b-1)^j*D.S*((geom z r.b)^(k+1)+r.b^(r.b-1)*(geom z r.b)^k) := by
  have sum (t : Nat) (l : lo ≤ t) (u : t ≤ hi) :
      r.b^j * potential r D (k+1) e t (f t) ≤
        r.b^j * potential r D (k+1) e lo (f lo) +
        (r.b-1)^j*D.S*sumLevels (extended r.b k) t := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction s with
    | zero => exact Nat.le_add_right _ _
    | succ s ih =>
      rw [← Nat.add_assoc,sumLevels,Nat.mul_add,← Nat.add_assoc]
      exact Nat.le_trans (step hr cert cheap (by omega) (seg.below _ (by omega) (by omega))
        (seg.portion _ (by omega) (by omega)) (phase _ (by omega) (by omega)))
        (Nat.add_le_add_right (ih (by omega)) _)
  have full := sumLevels_mono (extended r.b k) stop
  rw [budget (Nat.le_trans (by decide) cert.base)] at full
  exact Nat.le_trans (sum hi order (Nat.le_refl _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ full) _)

end Classification.General.UnitPrice

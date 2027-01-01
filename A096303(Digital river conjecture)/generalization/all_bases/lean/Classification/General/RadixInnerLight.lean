import Classification.General.RadixInnerPower

/-! The light weight pays for the overlap of the two cuts. The requirement 14j ≥ b leaves enough room at the common upper coefficient. -/
namespace Classification.General.Radix
namespace Inner

open Mass
variable {b n m j k t u q v x y d l a : Nat} {z : Weight}

theorem head_cap (hz : z.Valid) (pos : 0<j) (le : j≤b) :
    before z b j≤j*z.q^(b-1) := by
  have := Nat.mul_le_mul_right (z.q^(b-j)) (PreNarrow.cap hz pos)
  rwa [Nat.mul_assoc,← Nat.pow_add,show j-1+(b-j)=b-1 by omega] at this

theorem light_cal (hb : 128≤b) : PreInner.Calibrated b (PreObserve.z b) := by
  have valid := PreObserve.valid hb
  let z := PreObserve.z b
  refine ⟨valid,?_,?_⟩
  · have start := PreObserve.slow hb
    obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (by unfold PreInner.slow;omega : PreInner.slow b≤b)
    have power : z.q^b=z.q^PreInner.slow b*z.q^r :=
      (congrArg (fun t => z.q^t) eq).trans (Nat.pow_add _ _ _)
    have other : z.n^b=z.n^PreInner.slow b*z.n^r :=
      (congrArg (fun t => z.n^t) eq).trans (Nat.pow_add _ _ _)
    change PreObserve.T b*z.q^b≤PreObserve.G b*z.n^b at start
    rw [power,other,← Nat.mul_assoc,← Nat.mul_assoc] at start
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans start (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt valid.2) r)))
      (Nat.pow_pos (by have := valid.2;unfold z;omega))
  have bound := PreObserve.exponent hb 0
  simp only [Nat.zero_add,Nat.mul_one] at bound
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le
    (by unfold PreInner.fast;omega : PreObserve.M b≤PreInner.fast b)
  rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul (PreObserve.fast hb) (Nat.pow_le_pow_left (Nat.le_of_lt valid.2) _)

theorem light_price (hb : 128≤b) (fit : 25*a≤19*b) :
    281*(PreObserve.z b).q^a≤300*(PreObserve.z b).n^a := by
  change 281*(12*b)^a≤300*(12*b-1)^a
  have loss := power_difference (n:=12*b-1) (q:=12*b) (by omega) a
  rw [Nat.mul_comm _ (12*b),Nat.mul_comm ((12*b-1)^a),Nat.mul_assoc 12,Nat.mul_assoc 12] at loss
  have step := Nat.mul_le_mul_right ((12*b)^a) fit
  rw [Nat.mul_assoc,Nat.mul_assoc 19] at step
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b)
  rw [Nat.mul_left_comm b 281,Nat.mul_left_comm b 300]
  omega

theorem light_test (hb : 128≤b) (pos : 0<j) (top : d≤12*j)
    (split : b=d+(j+j)) (fit : 25*a≤19*b) (pd : 0<d) :
    (PreObserve.z b).q^a*before (PreObserve.z b) b d <
    (PreObserve.z b).n^a*(geom (PreObserve.z b) b-before (PreObserve.z b) b j) := by
  have hz := PreObserve.valid hb
  let z := PreObserve.z b
  let T := z.q^(b-1)
  have step := PreObserve.tail_cost (j:=d) hb (by omega)
  change 11*((b-d)*T)≤12*(geom z b-before z b d) at step
  rw [show b-d=j+j by omega,Nat.add_mul] at step
  have first : before z b j≤j*T := head_cap hz pos (by omega)
  have last : before z b d≤d*T := head_cap hz pd (by omega)
  have gap := Nat.mul_le_mul_right T top
  rw [Nat.mul_assoc] at gap
  have positive : 0<j*T := Nat.mul_pos pos (Nat.pow_pos (by have := hz.2;unfold z;omega))
  have strict : 300*before z b d<281*(geom z b-before z b j) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=281)
  calc
    _ = 281*z.q^a*before z b d := (Nat.mul_assoc _ _ _).symm
    _ ≤ 300*z.n^a*before z b d := Nat.mul_le_mul_right _ (light_price hb fit)
    _ = z.n^a*(300*before z b d) := by ac_rfl
    _ < z.n^a*(281*(geom z b-before z b j)) := Nat.mul_lt_mul_of_pos_left strict (Nat.pow_pos hz.1)
    _ = 281*(z.n^a*(geom z b-before z b j)) := by ac_rfl
end Inner

end Classification.General.Radix

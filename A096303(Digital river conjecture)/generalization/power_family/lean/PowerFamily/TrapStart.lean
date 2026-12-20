import PowerFamily.Long
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def P := b^R.p₀
def trapH := 3*(b^R.k₀-1)
def cutoff := R.M+2*b

theorem pBound : 10≤R.p₀ ∧ R.p₀≤D ∧ R.p₀≤2*R.k₀+2 := by
  have := R.k₀_bounds
  unfold p₀
  omega

theorem gapSize :
    2*R.Δ≤b^R.k₀ ∧ 5*R.B≤b^(R.k₀+1) ∧
    R.trapH+(D*R.p₀+1)*b^(R.k₀+1)+R.Δ≤R.P := by
  have s := R.square
  have m := R.squareLarge
  have d := R.base
  have k := R.k₀_bounds
  have p := R.pBound
  have a := R.low
  have f := Nat.mul_le_mul_left D p.2.1
  have z := Nat.mul_le_mul_left D (by omega : R.p₀-1 ≤ D)
  have gain : R.Δ≤2*b^4 := by
    have e := Nat.mul_le_mul (by omega : D*(R.p₀-1)+1 ≤ R.M)
      (by omega : R.M+2*b ≤ 2*R.M)
    rw [Nat.mul_left_comm R.M,show R.M*R.M=b^4 from (Nat.pow_add b 2 2).symm] at e
    exact e
  have jump : 4*b^4 ≤ b^R.k₀ := by
    have := Nat.mul_le_mul_right (b^4) R.large
    have t := R.pow_mono (by omega : 4+1≤R.k₀)
    rw [Nat.pow_succ,Nat.mul_comm] at t
    omega
  have g := R.pow_mono (by omega : 4≤R.k₀+1)
  have j := R.Llarge
  refine ⟨by omega,by omega,?_⟩
  have e : (D*R.p₀+1+4)*b^(R.k₀+1) ≤ R.P := by
    have t := Nat.mul_le_mul_right (b^(R.k₀+1)) (by omega : D*R.p₀+1+4≤R.M)
    rw [M,← Nat.pow_add,show 2+(R.k₀+1)=R.p₀ by unfold p₀;omega] at t
    exact t
  rw [Nat.add_mul] at e
  have t := R.pow_mono (by omega : R.k₀≤R.k₀+1)
  unfold trapH;omega

theorem shortGrowth {v : Nat → Nat} {l t : Nat} (lt : l≤t)
    (h : R.Diagonal l t v) (init : v l≤R.trapH)
    (span : t-l≤b^(R.k₀+1)) : v t+R.Δ≤R.P := by
  have budget := R.gapSize.2.2
  have aux (j : Nat) (u : l≤j) (w : j≤t) :
      v j ≤ R.trapH+(D*R.p₀+1)*(j-l) := by
    induction u with
    | refl => exact Nat.le_trans init (Nat.le_add_right _ _)
    | @step i hi ih =>
      change l≤i at hi
      have a := ih (by omega)
      have p := Nat.mul_lt_mul_of_pos_left (by omega : i-l < b^(R.k₀+1))
        (by omega : 0<D*R.p₀+1)
      have bnd := R.lowDigits R.p₀ (v i) (by change _<R.P;omega)
      have e := h i hi w
      unfold F at e
      rw [show i.succ-l=i-l+1 by omega,Nat.mul_succ,Nat.succ_eq_add_one]
      omega
  have := aux t lt (by omega)
  have := Nat.mul_le_mul_left (D*R.p₀+1) span
  omega

theorem firstTrap {l : Nat} {v : Nat → Nat} (lt : l≤R.P)
    (h : R.Diagonal l R.P v) (phase : R.InPhase l R.P v)
    (lag : ∀ i, l≤i → i≤R.P → v i<i) (init : v l≤R.trapH) :
    v R.P + R.Δ ≤ R.P := by
  let N := b^(R.k₀+1)
  let q := R.M-1
  let A := q*N
  have pos := R.pow_pos (R.k₀+1)
  have m := R.Mpos
  have e : A+N=R.P := by
    unfold A q
    rw [← Nat.succ_mul,show (R.M-1).succ=R.M by omega]
    unfold N M
    rw [← Nat.pow_add,show 2+(R.k₀+1)=R.p₀ by unfold p₀;omega]
    rfl
  by_cases short : R.P-l≤N
  · exact R.shortGrowth lt h init short
  have d := R.low
  have cq : R.s q=2*D := by
    have := R.complement 2 0 (R.pow_pos 2)
    rw [Nat.sub_zero,R.s_zero] at this
    unfold q M
    omega
  have cost (i : Nat) (hi : i<N) : R.s (A+i)=2*D+R.s i := by
    unfold A N
    rw [R.prefixSum _ _ i hi,cq]
  let y := fun i => (v (A+i):Int)-A
  have z : R.Lag (R.k₀+1) y := by
    constructor
    · intro i hi
      change i≤N at hi
      have := lag (A+i) (by omega) (by omega)
      unfold y;omega
    · intro i hi a
      change i<N at hi
      have u := lag (A+i) (by omega) (by omega)
      have bnd := h (A+i) (by omega) (by omega)
      have t := cost (y i).toNat (by unfold y at *;omega)
      rw [show A+(y i).toNat=v (A+i) by unfold y at *;omega] at t
      rw [cost i hi] at bnd
      unfold y F at *
      rw [← Nat.add_assoc]
      omega
    · intro i hi a
      change i<N at hi
      unfold y at *
      have t := h (A+i) (by omega) (by omega)
      have c := R.complement R.p₀ (v (A+i)) (by change _ < R.P;change 0<N at pos;omega)
      change R.s (R.P-1-v (A+i))+_=D*R.p₀ at c
      have f := R.s_pos (R.P-1-v (A+i)) (by change 0<N at pos;omega)
      rw [cost i hi] at t
      unfold F at t
      rw [← Nat.add_assoc]
      rw [show R.p₀=R.k₀+1+2 by unfold p₀;omega,Nat.mul_add D] at c
      omega
    intro i hi _
    change i≤N at hi
    obtain ⟨k,t⟩ := phase (A+i) (by omega) (by omega)
    exact ⟨k,by unfold y;omega⟩
  have a := R.lagCap (by have := R.k₀_bounds;omega) z
  rw [Nat.add_sub_cancel] at a
  change 2*((v (A+N):Int)-A)+_≤2*(N:Int) at a
  rw [e] at a
  have := R.gapSize.1
  omega

end PowerFamily.Radix

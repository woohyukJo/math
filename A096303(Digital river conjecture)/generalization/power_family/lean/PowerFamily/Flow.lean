import PowerFamily.Floors
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Flow (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i < n → v (i+1)+R.s i+c=R.F (v i)

def Aligned (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i ≤ n → R.EqD (v i) ((i:Int)+c+1)

theorem phaseFlow {c l n : Nat} {v : Nat → Nat} (h : R.Flow c l n v)
    (i : Nat) (hi : l≤i) (hu : i<n) :
    R.EqD ((v (i+1):Int)-((i+1:Nat):Int)-c-1) (2*((v i:Int)-i-c-1)) := by
  have t := h i hi hu
  unfold F at t
  obtain ⟨m,e⟩ := R.sDiff i
  obtain ⟨q,d⟩ := R.sDiff (v i)
  exact ⟨q-m,by rw [Int.mul_sub (D:Int) q m];omega⟩

theorem alignFlow {c l n : Nat} {v : Nat → Nat} (h : R.Flow c l n v) :
    R.Aligned c (l+R.a) n v := by
  intro i hi hu
  let j := i-R.a
  let z := fun m => (v (j+m):Int)-((j+m:Nat):Int)-c-1
  have turn (m : Nat) (hm : m<R.a) : R.EqD (z (m+1)) (2*z m) :=
    R.phaseFlow h (j+m) (by unfold j;omega) (by unfold j;omega)
  obtain ⟨m,e⟩ := R.erase z turn
  unfold z at e
  rw [show j+R.a=i by unfold j;omega] at e
  exact ⟨m,by omega⟩

theorem alignedSlope {c l n : Nat} {v : Nat → Nat} (h : R.Aligned c l n v)
    (i : Nat) (hi : l≤i) (hu : i<n) : R.EqD (v (i+1)) ((v i:Int)+1) := by
  obtain ⟨p,e⟩ := h i hi (by omega)
  obtain ⟨q,d⟩ := h (i+1) (by omega) hu
  exact ⟨q-p,by rw [Int.mul_sub (D:Int) q p];omega⟩

theorem rangeBound :
    R.ceiling+3*D*(2*D)<2*R.B-1 := by
  have a := R.square
  have d := R.base
  have z := R.low
  have t := R.Blarge
  unfold ceiling V
  rw [Nat.mul_assoc 3,Nat.mul_left_comm D 2]
  omega

theorem shiftedCap {c l n : Nat} {v : Nat → Nat} (hc : c≤2*D)
    (h : ∀ i, l≤i → i<n → v (i+1)+R.s i+c≤R.F (v i))
    (al : R.Aligned c l n v) (init : v l≤R.M) :
    ∀ i, l≤i → i≤n → i≤b^4 →
       v i ≤ R.ceiling+3*D*(i+c-b^4) ∧ (i+c≤b^4 → v i ≤ R.cap (i+c)) := by
  intro i hi hu ht
  have small := R.squareLarge
  have range := R.rangeBound
  induction hi with
  | refl =>
    have := R.capRange (l+c)
    omega
  | @step i hi ih =>
    change l ≤ i at hi
    have a := ih (by omega) (by omega)
    have t := h i hi hu
    have u := R.capRange (i+1+c)
    rw [Nat.succ_eq_add_one] at *
    by_cases early : i+c<b^4
    · have p := al i hi (by omega)
      rw [← Int.natCast_add] at p
      have g := R.capStep (i+c) (v i) early p (a.2 (by omega))
      have e := R.addSmall i c
      rw [show i+c+1=i+1+c by omega] at g
      omega
    have l' := Nat.mul_le_mul_left (3*D) (by omega : i+c-b^4 ≤ 2*D)
    have e := R.belowTwo (v i) (by omega)
    rw [show i+1+c-b^4=i+c-b^4+1 by omega,Nat.mul_succ]
    unfold F at t
    omega

theorem starCost (i : Nat) (l : b^4≤i+5*R.M+R.a) (h : i<b^4) :
    2*D ≤ R.s i+5 := by
  have := R.exponentBound
  have := R.squareLarge
  have d := R.base
  let u := b^4-1-i
  have hu : u < 6*R.M := by unfold u;omega
  have p : 0<R.M := R.pow_pos 2
  let q := u/R.M
  have t : q<6 := (Nat.div_lt_iff_lt_mul p).mpr hu
  have l' := R.prefixSum q 2 (u%R.M) (Nat.mod_lt _ p)
  change R.s (q*R.M+u%R.M)=_ at l'
  rw [show q*R.M+u%R.M=u by unfold q;rw [Nat.mul_comm,Nat.div_add_mod],
    R.small q (by have := R.low;omega)] at l'
  have := R.lowDigits 2 (u%R.M) (Nat.mod_lt u p)
  have g := R.complement 4 u (by unfold u;omega)
  rw [show b^4-1-u=i by unfold u;omega] at g
  omega

end PowerFamily.Radix

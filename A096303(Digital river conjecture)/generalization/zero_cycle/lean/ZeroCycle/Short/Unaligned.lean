import ZeroCycle.Short.AlignedBound
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem ilog (x : Nat) (h : 0<x) : ∃ m, b^m ≤ x ∧ x < b^(m+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases l : x<b
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨m,a,u⟩ := ih (x/b) (Nat.div_lt_self h R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    refine ⟨m+1,?_,?_⟩
    · rw [Nat.pow_succ]
      exact (Nat.le_div_iff_mul_le R.pos).mp a
    rw [Nat.pow_succ b (m+1)]
    exact (Nat.div_lt_iff_lt_mul R.pos).mp u

theorem boostFour {H u : Nat} {c : Int} (hu : 4 ≤ u) (hc : c≤2*D+1)
    (h : R.Rev (c-1) H (b^u) false) : R.Rev c H (b^(4*u)) false := by
  have d := R.low
  apply R.boost (u:=u) (j:=2*u+3) (by omega) (by omega) (by omega) _ _ h
  · rw [Nat.mul_add D,Nat.mul_left_comm D 2]
    omega
  have a := R.linearGrowth u (by omega)
  have p := R.scaledGrowth (by omega : 0<u) (by omega : 4*u+3 < b^u)
  have q := R.pow_mono (by omega : u+1 ≤ 4*u-(2*u+3))
  rw [Nat.mul_add D] at p
  omega

theorem coarse {H n : Nat} (hn : 4 ≤ n) (hh : H ≤ b^n) (j : Nat)
    (hj : j ≤ D*n+2*D+1) :
    R.Rev ((j:Int)-(D*n:Nat)) H (b^(4^j*n)) false := by
  induction j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    intro c hc
    refine ⟨fun _ => H,?_⟩
    intro i
    dsimp only
    refine ⟨by omega,hh,?_⟩
    intro x hx _
    have := R.lowInclusive (by omega : 1≤n) (Nat.le_trans hx hh)
    unfold F
    omega
  | succ j ih =>
    have w := Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0<4) (n := j))
    rw [Nat.pow_succ 4,Nat.mul_comm (4^j),Nat.mul_assoc]
    apply R.boostFour (by omega) (by omega)
    rw [show (j.succ:Int)-(D*n:Nat)-1=(j:Int)-(D*n:Nat) by omega]
    exact ih (by omega)

theorem largeLength {m : Nat} (hm : R.B ≤ m) :
    let n := m/(4*D)
    4≤n ∧ D*(m+3) ≤ b^n ∧ D*n+2*D+1+n+4≤m ∧ 8≤m := by
  let n := m/(4*D)
  have d := R.low
  have l := R.base
  have big := R.Blarge
  have sm := R.squareLarge
  have p : 0<4*D := by omega
  have h : 5≤n := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a : m < (n+1)*(4*D) := (Nat.div_lt_iff_lt_mul p).mp
    (by change n<n+1;omega)
  have c := Nat.mul_le_mul_left n d
  have e : n*(4*D) ≤ m := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
  have f : m+3 ≤ b*(4*n+7) := by
    rw [l]
    shortArith
  have g : 4*n+7 < b^(n-2) := by
    have := R.linearGrowth (n-2) (by omega)
    omega
  have w := Nat.mul_le_mul_left b (Nat.le_of_lt g)
  have z := Nat.mul_le_mul (by omega : D≤b) (Nat.le_trans f w)
  rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,show 2+(n-2)=n by omega] at z
  refine ⟨by omega,z,?_,by omega⟩
  change D*n+2*D+1+n+4≤m
  rw [Nat.mul_left_comm n 4,Nat.mul_comm n D] at e
  rw [Nat.mul_comm n D] at c
  omega

theorem unalignedLarge {X : Nat} (hx : b^R.B ≤ X) :
    ∃ L, 20*D*L ≤ X ∧ R.Rev (2*D) X (b^L) false := by
  obtain ⟨m,a,u⟩ := R.ilog X (Nat.lt_of_lt_of_le (R.pow_pos _) hx)
  have hm : R.B ≤ m := by
    by_cases h : R.B≤m
    · exact h
    have := R.pow_mono (by omega : m+1≤R.B)
    omega
  let n := m/(4*D)
  obtain ⟨hn,g,t,l⟩ := R.largeLength hm
  let j := D*n+2*D+1
  have e : j+n+4≤m := t
  change D*(m+3) ≤ b^n at g
  have w := R.coarse (n:=n) hn g j (Nat.le_refl _)
  change R.Rev ((j:Int)-(D*n:Nat)) _ _ false at w
  rw [show (j:Int)-(D*n:Nat)=2*D+1 by unfold j;omega] at w
  have r := R.powPivot (C:=2*D) (H:=X) (m+1)
    (by omega : X ≤ b^(m+1)+D*(m+3)) (by rw [Nat.mul_add,Nat.mul_add D m];omega) w
  have d := R.low
  have big := R.Blarge
  have sm := R.squareLarge
  refine ⟨b^(m-3),?_,?_⟩
  · have d' : 20*D≤b^3 := by change _ ≤ R.B;omega
    have q := Nat.mul_le_mul_right (b^(m-3)) d'
    rw [← Nat.pow_add,show 3+(m-3)=m by omega] at q
    omega
  have l1 := R.linearGrowth (m-3) (by omega)
  have p := Nat.pow_le_pow_left (by have := R.large;omega : 4≤b) j
  have k := Nat.mul_le_mul p (Nat.le_of_lt (R.grows n))
  rw [← Nat.pow_add] at k
  have z := R.powStrict (by omega : j+n<m-3)
  have m1 := R.double (by omega : m+1 < b^(m-3))
  have m2 := R.double (by omega : 4^j*n < b^(m-3))
  exact R.revMono r (by omega) (by omega) (by omega)
end ZeroCycle.Short.Radix

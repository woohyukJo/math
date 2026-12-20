import ZeroCycle.Short.Tower
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

structure Size (k H U J : Nat) : Prop where
  floor : 4*(D*k)+4*D+R.startup+10 ≤ H
  peak : 8*(U+1) ≤ b^(k-3)
  delay : 4*(J+R.startup+5)*(D*k+2*D+1) ≤ b^(k-3)
  late : R.Late H U J
  forward : R.Fwd H U
  periodEq : J=b^(8*(k/128)+1)
  cycle : R.Cycle H U (b^(8*(k/128)+1)) true
  period : ∀ c, R.Periodic H U 1 c J (8*(k/128)+1) true
  window : ∃ A V, R.Fwd A V ∧ U+2*(D*k)+2*D+8 ≤ A ∧ A≤V ∧
    V+1≤R.W (R.param k) ∧ V+1≤R.W (D*k) ∧ V+1 < b^k
  short : 8*(k/128)+1 ≤ k-1

theorem huge (n : Nat) (hn : 5≤n) : 1024*n+1024≤b^n := by
  induction hn with
  | refl =>
    have u := Nat.pow_le_pow_left R.large 5
    omega
  | @step k _ ih =>
    have := Nat.mul_le_mul_left (b^k) R.large
    rw [Nat.pow_succ];omega

theorem veryBig (k : Nat) (hk : b^R.B≤k) : 10000≤k ∧ 100*D≤k := by
  have a := R.Blarge
  have := R.squareLarge
  have := R.low
  have := R.huge R.B (by omega)
  omega

theorem towerSize (k : Nat) (hk : b^R.B≤k) : ∃ H U J, R.Size k H U J := by
  have big := R.veryBig k hk
  let p := k/128
  have hp : 50≤p := by unfold p;omega
  have l := R.low
  have d := R.base
  have a := R.exponentBound
  unfold startup at a
  let H := b^p
  let U := b^(4*p)
  let J := b^(8*p+1)
  have floor : 4*(D*k)+4*D+R.startup+10 ≤ H := by
    have h := R.huge (p-1) (by omega)
    have t := Nat.mul_le_mul_left D (by unfold p at *;omega : 4*k+6≤b^(p-1))
    have v := Nat.mul_le_mul_right (b^(p-1)) (by omega : D≤b)
    rw [Nat.mul_comm b,← Nat.pow_succ,show (p-1).succ=p by omega] at v
    rw [Nat.mul_add,Nat.mul_left_comm D 4] at t
    unfold H startup
    omega
  have h1 : H≤U := R.pow_mono (by omega)
  have h2 : U≤J := R.pow_mono (by omega)
  have h3 : U*b^2≤b^(k-3) := by
    unfold U;rw [← Nat.pow_add];apply R.pow_mono;unfold p;omega
  have u := Nat.mul_le_mul_left U (Nat.pow_le_pow_left R.large 2)
  have t := R.pow_pos (4*p)
  have late := R.latePower p (by omega)
  have cyc := R.closeCycle (R.forward p (by omega)) (by omega) (by omega : 2*(4*p)+1≤8*p+1)
  refine ⟨H,U,J,floor,by change 0<U at t;omega,?_,late,R.forward p (by omega),rfl,cyc,
    fun c => R.periodic cyc 1 c J (fun i hi => R.s_pos _ ((Nat.le_div_iff_mul_le
      (R.pow_pos _)).mpr (by rw [Nat.one_mul];exact hi))),?_,by omega⟩
  · have z := Nat.mul_le_mul_left J R.large
    have := R.grows (8*p+1)
    change _<J at this
    have m := Nat.mul_le_mul (by unfold startup;omega : 4*(J+R.startup+5) ≤ J*b)
      (by omega : D*k+2*D+1 ≤ H)
    apply Nat.le_trans m
    unfold J H
    rw [← Nat.pow_succ,← Nat.pow_add]
    exact R.pow_mono (by unfold p;omega)
  have q := R.clockLarge (by unfold p at *;omega : 5*(20*p+1+1)≤k)
  have r := R.powStrict (by omega : 20*p<20*p+1)
  have f : R.W (R.param k) ≤ R.W (D*k) := R.pow_mono ((Nat.le_div_iff_mul_le
    (show 0<5*D by omega)).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans (divProduct (by omega : 0<5*D)).1 (Nat.sub_le _ _)))
  have v : R.W (D*k)<b^k := by
    apply R.powStrict
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<5*D)).mpr
    rw [Nat.mul_comm k,Nat.mul_assoc]
    have := Nat.mul_pos R.dPos (by omega : 0<k)
    omega
  have aux : U*b ≤ b^(5*p) := by
    unfold U;rw [← Nat.pow_succ]; apply R.pow_mono;omega
  have := Nat.mul_le_mul_left U R.large
  have w := R.forward (5*p) (by omega)
  rw [show 4*(5*p)=20*p by omega] at w
  exact ⟨_,_,w,by omega,R.pow_mono (by omega),by omega,by omega,by omega⟩
end ZeroCycle.Short.Radix

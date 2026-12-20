import ZeroCycle.Short.FwdBounds
import ZeroCycle.Short.Boost
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem divProduct {K m : Nat} (h : 0<m) :
    m*(K/m) ≤ K ∧ K<m*(K/m)+m := by
  have := Nat.div_add_mod K m
  have := Nat.mod_lt K h
  omega

theorem wordLength {K : Nat} (hk : 100*D≤K+1) :
    K+1<R.W K ∧ b*R.W K≤R.U K ∧ R.startup≤R.W K := by
  have d := R.low
  have l := R.base
  have a := divProduct (K:=K) (by omega : 0<5*D)
  have g := divProduct (K:=K) (by omega : 0<2*D)
  let n := K/(5*D)
  have h : 19 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0<5*D)).mpr (by omega)
  have eq : n+1 ≤ K/(2*D) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*D)).mpr
    change 5*D*n≤_ ∧ _ at a
    rw [Nat.mul_assoc] at a
    rw [Nat.succ_mul,Nat.mul_comm n,Nat.mul_assoc]
    omega
  have pow : R.W K*b≤R.U K := by
    unfold W U
    rw [← Nat.pow_succ]
    exact R.pow_mono eq
  have z := R.linearGrowth (n-1) (by omega)
  have p := Nat.mul_lt_mul_of_pos_left (show 5*(n+1)+2<b^(n-1) by omega) R.pos
  rw [Nat.mul_comm b (b^(n-1)),← Nat.pow_succ,show (n-1).succ=n by omega] at p
  have q := Nat.mul_le_mul_right (5*(n+1)+2) (show D≤b by omega)
  change 5*D*n≤K ∧ K<5*D*n+5*D at a
  rw [Nat.mul_assoc 5 D] at a
  rw [Nat.mul_add,Nat.mul_left_comm D 5,Nat.mul_succ] at q
  have e : K+1<R.W K := by change _<b^n;omega
  rw [Nat.mul_comm] at pow
  have := R.exponentBound
  exact ⟨e,pow,by omega⟩

theorem initialStep {K e : Nat} (hk : 100*D≤K+1) (he : e≤1) (i n : Nat)
    (hi : R.U K-R.W K≤i) (hu : i<R.U K) (hn : n<R.W K)
    (y : Int) (hl : -(K/2:Nat)-(n:Int)-1 ≤ y) (hy : y≤(K:Int)+n+1) :
    -(K/2:Nat)-(n:Int) ≤ R.update K e i y ∧ R.update K e i y ≤ (K:Int)+n := by
  have w := R.wordLength hk
  have d := R.low
  have l := R.large
  have a := divProduct (K:=K) (by omega : 0<5*D)
  have g := divProduct (K:=K) (by omega : 0<2*D)
  rw [Nat.mul_assoc 5 D] at a
  rw [Nat.mul_assoc 2 D] at g
  have z := Nat.mul_le_mul_left (R.W K) l

  have x := R.lowDigits (K/(5*D)) (R.U K-1-i) (by change _ < R.W K;omega)
  have c := R.complement (K/(2*D)) i hu
  change R.s (R.U K-1-i)+_=_ at c
  have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0<2*D)).mpr;omega :
      1≤K/(2*D)) (x:=i+e) (by change _ ≤ R.U K;omega)
  have y1 := R.lowDigits (K/(5*D)+1) y.toNat (by
    rw [Nat.pow_succ];change _<R.W K*b;omega)
  have y2 := R.lowDigits (K/(5*D)+1) (-1-y).toNat (by
    rw [Nat.pow_succ];change _<R.W K*b;omega)
  rw [Nat.mul_succ] at y1 y2
  unfold update
  split <;> omega

theorem initial {K e : Nat} (hk : 100*D≤K+1) (he : e≤1) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K))) :
    -((K/2:Nat):Int) ≤ y (R.U K-R.W K) ∧ y (R.U K-R.W K) ≤ K := by
  have w := R.wordLength hk
  have l := Nat.le_mul_of_pos_left (R.W K) R.pos
  let t := R.U K-R.W K
  have aux (n : Nat) (hn : n≤R.W K)
      (hl : -((K/2:Nat):Int)-n≤y (t+n)) (hu : y (t+n)≤(K:Int)+n) :
      -((K/2:Nat):Int) ≤ y t ∧ y t ≤ K := by
    induction n with
    | zero => rw [Nat.add_zero] at *;omega
    | succ n ih =>
      have p := R.initialStep hk he (t+n) n (by unfold t;omega) (by unfold t;omega) hn
        (y (t+(n+1))) (by omega) (by omega)
      rw [← Nat.add_assoc,← tr (t+n) (by unfold t;omega)] at p
      exact ih (by omega) p.1 p.2
  unfold Within at hy
  have eq : t+R.W K=R.U K := by unfold t;omega
  exact aux (R.W K) (by omega) (by rw [eq];omega) (by rw [eq];omega)

end ZeroCycle.Short.Radix

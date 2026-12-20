import ZeroCycle.Short.Setup
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem pairedDigits {k N c d a : Nat} (hn : N=b^k)
    (rule : ∀ r<c, r≤d ∧ r<b ∧ R.s (d-r)+r=a)
    (i : Nat) (hi : i<c*N) :
    R.s ((d+1)*N-1-i)+R.s i=D*k+a := by
  have pos : 0<N := by rw [hn]; exact R.pow_pos _
  let r := i/N
  let u := i%N
  have rr : r<c := (Nat.div_lt_iff_lt_mul pos).mpr hi
  obtain ⟨l,m,s⟩ := rule _ rr
  have ru : u<N := Nat.mod_lt _ pos
  have p : i=r*N+u := by unfold r u;rw [Nat.mul_comm,Nat.div_add_mod]
  have w := R.prefixSum r k u (by omega)
  rw [← hn,← p,R.small r m] at w
  have z := R.prefixSum (d-r) k (N-1-u) (by omega)
  have h := Nat.mul_le_mul_right N l
  rw [← hn,show (d-r)*N+(N-1-u)=(d+1)*N-1-i by rw [Nat.sub_mul,Nat.succ_mul];omega] at z
  have t := R.complement k u (by omega)
  rw [← hn] at t
  omega

theorem pairedState {k N c : Nat} (hn : N=b^k) (hc : 1≤c) (hu : c≤D)
    (i : Nat) (hi : i<c*N) :
    R.s (c*N-1-i)+R.s i=D*k+c-1 := by
  have h := R.pairedDigits (k:=k) (d:=c-1) (a:=c-1) hn (c:=c) (by
    intro r l
    have := R.base
    rw [R.small (c-1-r) (by omega)]
    omega) i hi
  rw [Nat.sub_add_cancel hc] at h
  omega

theorem pairedClock {k N c : Nat} (hn : N=b^k) (hu : c≤D)
    (i : Nat) (hi : i<c*N) : R.s ((c+1)*N-1-i)+R.s i=D*k+c := by
  apply R.pairedDigits hn _ i hi
  intro r l
  have := R.base
  rw [R.small (c-r) (by omega)]
  omega

theorem pairedOuter {k N : Nat} (hn : N=b^k)
    (i : Nat) (hi : i<D*N) : R.s ((2*D+1)*N-1-i)+R.s i=D*k+D := by
  apply R.pairedDigits hn _ i hi
  intro r l
  have := R.base
  have := R.low
  rw [show 2*D-r=b*1+(D-1-r) by omega,R.digit _ _ (by omega),R.small 1 (by omega)]
  omega

variable {R} {k N c M K e U : Nat}
structure TraceBounds (s : R.Setup k N c M K e U) (y : Nat → Int) : Prop where
  steps : R.Trace K e (R.U K) y
  phase : ∀ i≤(2*D+1)*N, R.EqD (y i) ((i:Int)-2)
  high : ∀ i≤(2*D+1)*N, y i≤(M:Int)+U
  low : ∀ i≤(2*D+1)*N, -(R.s i:Int) ≤ y i

theorem Setup.boundsFor (s : R.Setup k N c M K e U) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K)))
    (aligned : R.EqD (y (R.U K)) ((R.U K:Int)-2)) :
    TraceBounds s y := by
  have h := s.raw tr hy aligned
  have l := s.time
  have m := s.bounds
  have q := s.kl
  have u := s.ku
  refine ⟨tr,fun i hi => (h i (by omega)).2.2,fun i hi => (h i (by omega)).2.1,?_⟩
  intro i hi
  have ub := (h (i+1) (by omega)).1
  have a := s.digit (i:=(-1-y (i+1)).toNat) (by omega)
  have g := s.cost (i+e) (by have := s.he;omega)
  have z : D*(k+2)=D*k+D*2 := Nat.mul_add _ _ _
  rw [tr i (by omega)]
  unfold update
  split <;> omega

end ZeroCycle.Short.Radix

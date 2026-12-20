import ZeroCycle.Short.Initial
import ZeroCycle.Short.Trap
import ZeroCycle.Short.Seed
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- The single and double descents share the same initial reduction.
    Pivots have c=1 or c=D. -/
structure Setup (k N c M K e U : Nat) : Prop where
  hk : 5≤k
  hn : N=b^k
  hc : c=1 ∨ c=D
  hm : M=c*N
  he : e≤1
  kl : M≤K+2
  ku : K≤M
  phase : R.EqD ((K:Int)+1) e
  rev : R.Rev c (D*k+D) U true
  small : U<N

variable {R} {k N c M K e U : Nat}
theorem Setup.bounds (s : R.Setup k N c M K e U) :
    N≤M ∧ M≤D*N ∧ 100*D≤K+1 ∧ 32*(D*(k+2)+1)≤N := by
  have l := s.hk
  have d := R.low
  have q := R.base
  have cl := s.hc
  have a := Nat.mul_le_mul_right N (show c≤D by omega)
  have h := Nat.le_mul_of_pos_left N (by omega : 0<c)
  rw [← s.hm] at h a
  have pow := R.linearGrowth (k-2) (by omega)
  have u : 5*(k+3) ≤ b^(k-2) := by omega
  have v := Nat.mul_le_mul_left R.M u
  have eq : R.M*b^(k-2)=N := by
    unfold Radix.M
    rw [← Nat.pow_add,show 2+(k-2)=k by omega,s.hn]
  rw [eq,Nat.mul_left_comm R.M 5] at v
  have w := Nat.mul_le_mul_right (k+3) R.squareLarge
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 7,show k+3=k+2+1 by omega,Nat.mul_succ D] at w
  rw [← show k+3=k+2+1 by omega] at w
  have t := s.kl
  have := Nat.mul_le_mul_left D (by omega : 7≤k+2)
  omega

theorem Setup.time (s : R.Setup k N c M K e U) :
    (2*D+1)*N+R.startup+2 ≤ R.U K-R.W K := by
  have u := s.bounds
  have w := R.wordLength u.2.2.1
  have l := s.hk
  have d := R.low
  have q := R.base
  have p : b^(k+2)≤R.W K := R.pow_mono
    ((Nat.le_div_iff_mul_le (by omega : 0<5*D)).mpr (by
      have := s.kl
      rw [Nat.mul_comm (k+2),Nat.mul_assoc]
      omega))
  have a : (2*D+1)*N ≤ R.W K := by
    rw [Nat.add_comm,Nat.pow_add,← s.hn] at p
    have z : 2*D+1≤b^2 := by change _≤R.M;have := R.squareLarge;omega
    exact Nat.le_trans (Nat.mul_le_mul_right N z) p
  have := Nat.mul_le_mul_right (R.W K) R.large
  omega

theorem Setup.cost (s : R.Setup k N c M K e U) (i : Nat) (hi : i≤(2*D+1)*N+1) :
    R.s i ≤ D*(k+2) := by
  have a := s.bounds
  have d := R.low
  have v := Nat.mul_le_mul_right N (show 2*D+2≤b^2 by change _≤R.M;have := R.squareLarge;omega)
  rw [show 2*D+2=2*D+1+1 by omega,Nat.succ_mul] at v
  apply R.lowDigits
  rw [Nat.add_comm,Nat.pow_add,← s.hn]
  omega

theorem Setup.digit (s : R.Setup k N c M K e U) {i : Nat} (hi : i<M) :
    R.s i ≤ D*k+D := by
  have a := s.bounds
  have p := R.base
  have h : i < b^(k+1) := by
    rw [Nat.pow_succ,← s.hn,Nat.mul_comm]
    have w : b*N=D*N+N := by rw [p,Nat.succ_mul]
    omega
  have := R.lowDigits _ _ h
  rwa [Nat.mul_succ] at this

theorem Setup.pc (s : R.Setup k N c M K e U) : R.s M=c := by
  have := R.base
  have := s.hc
  have := R.low
  have t := R.prefixSum c k 0 (R.pow_pos _)
  rw [← s.hn,Nat.add_zero,R.small c (by omega),R.s_zero,Nat.add_zero,← s.hm] at t
  exact t

theorem Setup.raw (s : R.Setup k N c M K e U) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K)))
    (aligned : R.EqD (y (R.U K)) ((R.U K:Int)-2)) :
    ∀ i≤R.U K-R.W K, -((K/2:Nat):Int) ≤ y i ∧ y i ≤ (M:Int)+U ∧ R.EqD (y i) ((i:Int)-2) := by
  have a := s.bounds
  have w := R.wordLength a.2.2.1
  have d := R.low
  have p := R.base
  have hK := s.ku
  have g := divProduct (K:=K) (by omega : 0<2*D)
  rw [Nat.mul_assoc] at g
  have init := R.initial a.2.2.1 s.he tr hy
  obtain ⟨f,hf⟩ := s.rev c (by omega)
  let T := R.U K-R.W K
  have phase (i : Nat) (hi : i≤T) := R.alignedTrace tr s.phase aligned i (by unfold T at *;have := s.time;omega)
  have both (n i : Nat) (e' : i+n=T) :
      -((K/2:Nat):Int) ≤ y i ∧ y i ≤ (M:Int)+f i := by
    induction n generalizing i with
    | zero =>
      rw [Nat.add_zero] at e'
      subst i
      unfold T at *
      omega
    | succ n ih =>
      have prev := ih (i+1) (by omega)
      have l := hf i
      have r := hf (i+1)
      have lt : i<R.U K := by unfold T at *;omega
      have t := R.lowDigits (K/(2*D)) i lt
      have ce := s.he
      have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0<2*D)).mpr;omega :
        1≤K/(2*D)) (x:=i+e) (by change _≤R.U K;omega)
      have u := s.digit (i:=(-1-y (i+1)).toNat) (by omega)
      have hk := s.kl
      have ex : D*(k+2)=D*k+D*2 := Nat.mul_add _ _ _
      rw [tr _ lt]
      unfold update
      split
      next pos =>
        refine ⟨by omega,?_⟩
        by_cases low : (y (i+1)).toNat<M
        · have := s.digit low;omega
        let z := (y (i+1)).toNat-M
        have hz : z≤f (i+1) := by unfold z;omega
        have eq : M+z=(y (i+1)).toNat := by unfold z;omega
        have h := R.subadd M z
        rw [eq,s.pc] at h
        have ready : R.EqD z ((i:Int)-c-1) := by
          obtain ⟨r,s1⟩ := phase (i+1) (by omega)
          obtain ⟨q,s2⟩ := R.digitPhase M
          rw [s.pc] at s2
          exact ⟨r-q,by rw [Int.mul_sub];omega⟩
        have := l.2.2 z hz (fun _ => ready)
        unfold F at *
        omega
      omega
  intro i hi
  have := both (T-i) i (by unfold T;omega)
  have := (hf i).2.1
  exact ⟨by omega,by omega,phase i hi⟩

end ZeroCycle.Short.Radix

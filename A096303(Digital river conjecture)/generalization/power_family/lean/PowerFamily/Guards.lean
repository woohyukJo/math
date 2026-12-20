import PowerFamily.Unaligned
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Left displacements are at most U. At the boundary, each step with a
    persistent loss removes at least D(k−u) units of lag. -/
structure Guard (k U u : Nat) : Prop where
  rev : R.Rev (-1) (D*k) (U-1) true
  room : U+1≤b^k
  digits : ∀ x<U, R.s x ≤ D*u
  gap : U ≤ (D-1)*(D*(k-u))
  short : u≤k

theorem smallGuard (k : Nat) (hk : 4≤k) (h : D*k ≤ R.M) :
    R.Guard k (R.M+2*D+1) 2 := by
  have d := R.low
  have s := R.square
  have m := R.squareLarge
  have l := R.Blarge
  have t := R.pow_mono (by omega : 3 ≤ k)
  change R.B≤b^k at t
  refine ⟨R.revMono R.revMinus (by omega) h (by omega),by omega,
    fun x hx => ?_,?_,by omega⟩
  · have := R.seedDigits x (by omega)
    omega
  have a := Nat.mul_le_mul_left D (by omega : 2 ≤ k-2)
  have bnd := Nat.mul_le_mul_left (D-1) a
  have := Nat.mul_le_mul_left D d
  have e : (D-1)*D+D=D*D := by
    rw [← Nat.succ_mul,show (D-1).succ=D by omega]
  rw [← Nat.mul_assoc (D-1) D 2] at bnd
  omega

theorem gapArithmetic (k p : Nat) (l : 4*(p+2) ≤ k) :
    (b+2)*(D*k)+2 ≤ 2*((D-1)*(D*(k-(p+2)))) := by
  have d := R.low
  have q := R.base
  have a := Nat.mul_le_mul_left D l
  have t := Nat.mul_le_mul_left (D-1) (show 3*(D*k)≤4*(D*(k-(p+2))) by
    rw [Nat.mul_sub D k, Nat.mul_left_comm D 4] at *;omega)
  have le : 2*(b+2)+1 ≤ 3*(D-1) := by omega
  have f := Nat.mul_le_mul_right (D*k) le
  have z := Nat.mul_le_mul_left D (show 4 ≤ k by omega)
  rw [Nat.mul_left_comm (D-1) 3,Nat.mul_left_comm (D-1) 4] at t
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc 3] at f
  omega

theorem carryLength (k p : Nat) (low : 2≤p) (h : b^p≤D*k) : 4*(p+2)≤k := by
  have d := R.base
  have e := R.pow_pos (p-1)
  have t : b*b^(p-1)=b^p := by
    rw [Nat.mul_comm,← Nat.pow_succ,show (p-1).succ=p by omega]
  have m : k>b^(p-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    have q := congrArg (fun x => x*b^(p-1)) d
    dsimp only at q
    rw [Nat.succ_mul] at q
    omega
  by_cases small : p=2
  · subst p; simp only [Nat.reduceSub,Nat.pow_one] at m;have := R.large;omega
  have := R.linearGrowth (p-1) (by omega)
  omega

theorem largeGuard (k p : Nat) (low : 2≤p) (a : b^p≤D*k) (h : D*k < b^(p+1)) :
    ∃ U, R.Guard k U (p+2) := by
  have d := R.low
  have q := R.base
  have e := R.carryLength k p low a
  have f := R.gapArithmetic k p e
  have g := R.carryAligned p low
  have l := R.double (by omega : p+1 < p+2)
  have t := R.double (by omega : p < p+1)
  have w := R.pow_pos p
  have bnd := R.pow_mono (by omega : p+2 ≤ k)
  have aux {P : Nat} (small : D*k ≤ P) (hi : P ≤ b^(p+1)) (s : R.s P≤2)
      (slope : 2*(P+2*b^p) ≤ (b+2)*(D*k)) : R.Guard k (P+2*b^p+1) (p+2) := by
    suffices base : R.Rev (-1) (D*k) (P+2*b^p) true by
      refine ⟨by rw [Nat.add_sub_cancel];exact base,by omega,?_,by omega,by omega⟩
      exact fun x hx => R.lowDigits _ _ (by omega)
    apply R.pivotRev (by omega : D*k≤P+D*(p+1))
    · intro x hx
      have := R.lowDigits (p+1) x (by omega)
      unfold F;omega
    exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _)
  by_cases r : D*k ≤ 2*b^p
  · have u := R.prefixSum 2 p 0 w
    rw [Nat.add_zero,R.small 2 (by omega),R.s_zero] at u
    have m := Nat.mul_le_mul (by omega : 8 ≤ b+2) a
    exact ⟨_,aux r (by omega) (by omega) (by omega)⟩
  have m := Nat.mul_le_mul_left (b+2) (by omega : 2*b^p≤D*k)
  rw [Nat.mul_left_comm (b+2) 2,Nat.add_mul] at m
  have pwr : b*b^p=b^(p+1) := by rw [Nat.mul_comm,Nat.pow_succ]
  exact ⟨_,aux (Nat.le_of_lt h) (Nat.le_refl _) (by rw [R.powSum];omega) (by omega)⟩

theorem guards (k : Nat) (hk : 4 ≤ k) : ∃ U u, R.Guard k U u := by
  by_cases h : D*k ≤ R.M
  · exact ⟨_,_,R.smallGuard _ hk h⟩
  obtain ⟨p,l,r⟩ := R.ilog (D*k) (Nat.mul_pos R.dPos (by omega))
  have a : 2≤p := by
    by_cases m : p+1≤2
    · have u : b^(p+1) ≤ R.M := R.pow_mono m
      omega
    omega
  obtain ⟨U,g⟩ := R.largeGuard k p a l r
  exact ⟨U,_,g⟩
end PowerFamily.Radix

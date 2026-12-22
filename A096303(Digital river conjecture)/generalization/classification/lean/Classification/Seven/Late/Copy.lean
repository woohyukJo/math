import Classification.Seven.Late.Defs

namespace Classification.Seven.Late

variable {n e i j x y : Nat} {z w : Int}

/-- Translate the interior copy up to its first hit. Even a negative
    local input represents a nonnegative global height. -/
theorem copy (p : Run n 0 i z j y) (time : j≤7^n) (hit : 7^n≤y) :
    ∃ k u : Nat, k≤2*7^n ∧ 2*7^n≤u ∧
      Run (n+1) e (7^n+i) ((7^n:Nat)+z) k u := by
  generalize h : (y:Int)=w at p
  induction p with
  | refl i v =>
    subst v
    refine ⟨7^n+i,7^n+y,by omega,by omega,?_⟩
    rw [Int.natCast_add]
    exact .refl _ _
  | @next i j v w safe rest ih =>
    have early := rest.order
    by_cases done : (7^n:Nat)≤v
    · refine ⟨7^n+i,7^n+v.toNat,by omega,by omega,?_⟩
      rw [Int.natCast_add,Int.toNat_of_nonneg (by omega : 0≤v)]
      exact .refl _ _
    have pos : 0<7^n := R.pow_pos _
    have upper : 0<7^(n+1) := R.pow_pos _
    have shift (t : Nat) (lt : t<7^n) : R.s (7^n+t)=1+R.s t := by
      have g : R.s (1*7^n+t)=R.s 1+R.s t := R.prefixSum 1 n _ lt
      rwa [Nat.one_mul,R.small 1 R.nontriv] at g
    have clk := shift i (by omega)
    have eq : step (n+1) e (7^n+i) ((7^n:Nat)+v)=(7^n:Nat)+step n 0 i v := by
      rw [step, if_pos (by omega),step]
      split
      · have := shift v.toNat (by omega)
        rw [show ((7^n:Nat)+v : Int).toNat=7^n+v.toNat by omega]
        omega
      have val : R.s (7^n-1-(-1-v).toNat)+R.s (-1-v).toNat=6*n :=
        R.complement n _ (by change _<7^n;omega)
      rw [show ((7^n:Nat)+v : Int).toNat=7^n-1-(-1-v).toNat by omega]
      rw [Nat.add_zero]
      omega
    obtain ⟨t,u,lo,hi,q⟩ := ih time h
    refine ⟨t,u,lo,hi,.next (by omega) ?_⟩
    rwa [eq]

end Classification.Seven.Late

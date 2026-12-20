import PowerFamily.TrapStart
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem Hentry : D*R.p₀ ≤ R.H := by
  have h := Nat.mul_le_mul_left D R.pBound.2.2
  unfold H
  rw [Nat.mul_comm (2*R.k₀+2)]
  exact h

theorem Psize : 2*R.B < R.P := R.double (by have := R.pBound;omega : 3<R.p₀)

theorem slowAt {Q i x : Nat} (hq : R.EqD Q 1) (hx : x<R.P)
    (phase : R.EqD x ((Q+i:Nat):Int)) :
    R.F x ≤ x+R.s i+(D*(R.p₀-1)+1) := by
  let w := R.P-1-x
  have d := R.low
  have l := R.pBound
  have eq : R.EqD (R.P:Int) 1 := R.powPhase _
  have a : R.EqD ((R.s w:Int)+R.s i) (-1) := by
    obtain ⟨r,e⟩ := hq
    obtain ⟨m,q⟩ := eq
    obtain ⟨j,t⟩ := phase
    obtain ⟨k,u⟩ := R.sDiff w
    obtain ⟨s,f⟩ := R.sDiff i
    refine ⟨m-r-j+k+s,?_⟩
    rw [Int.mul_add,Int.mul_add,Int.mul_sub,Int.mul_sub]
    unfold w at *
    omega
  have min := a.step (by omega)
  have c := R.complement R.p₀ x hx
  change R.s w + R.s x = _ at c
  have bnd := Nat.mul_le_mul_left D (show 1≤R.p₀ by omega)
  unfold F
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem delayed {l t Q : Nat} {v : Nat → Nat}
    (hq : R.EqD Q 1) (cost : ∀ j<Q, R.s (Q+j)=1+R.s j)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v)
    (init : v l ≤ R.trapH) (prior : l≤Q → v Q+R.Δ≤R.P)
    (i : Nat) (u : i≤Q) (low : l≤Q+i) (high : Q+i≤t) (atP : R.P≤v (Q+i)) :
    R.cutoff≤i := by
  let w := D*(R.p₀-1)+1
  have p : R.Δ=w*R.cutoff := rfl
  have f : R.trapH + R.Δ ≤ R.P := by have := R.gapSize;omega
  have pos : 0<w := by unfold w;omega
  have aux (j : Nat) (hj : j≤i) (a : l≤Q+j) (sm : j<R.cutoff) :
      v (Q+j)+R.Δ ≤ R.P+w*j := by
    induction j with
    | zero => rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero];exact prior a
    | succ j ih =>
      by_cases first : l=Q+(j+1)
      · rw [← first];omega
      have h := ih (by omega) (by omega) (by omega)
      have m := Nat.mul_lt_mul_of_pos_left (show j<R.cutoff by omega) pos
      have bnd := R.slowAt hq (by omega : v (Q+j)<R.P)
        (ph (Q+j) (by omega) (by omega))
      have e := flow (Q+j) (by omega) (by omega)
      rw [cost j (by omega)] at e
      rw [← Nat.add_assoc,Nat.mul_succ]
      change R.F (v (Q+j)) ≤ v (Q+j)+R.s j+w at bnd
      omega
  by_cases h : i<R.cutoff
  · have := aux _ (by omega) low h
    have := Nat.mul_lt_mul_of_pos_left h pos
    omega
  omega

end PowerFamily.Radix

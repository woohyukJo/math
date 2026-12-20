import ZeroCycle.Short.TrapStart
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem Hentry : D*R.p₀ ≤ R.H := by
  exact R.size.2.2.2.2.2

theorem Psize : 2*R.B < R.P := R.double (by have := R.pBound;omega : 3<R.p₀)

def expense (i : Nat) :=
  if D=5 then 26-5*(ds 6 i/5) else D*(R.p₀-1)+1

def spent : Nat → Nat
  | 0 => 0
  | i+1 => spent i+R.expense i

def sixSum : Nat → Nat
  | 0 => 0
  | i+1 => sixSum i+(26-5*(ds 6 i/5))

theorem smallSpend (i : Nat) (hi : i<R.cutoff) : R.spent i<R.Δ := by
  by_cases s : D=5
  · have eq : R.spent i=sixSum i := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [spent,sixSum,expense,if_pos s,ih]
    rw [eq,Δ,if_pos s]
    rw [cutoff,if_pos s] at hi
    have check : every (fun n => decide (sixSum n<930)) 40=true := by decide +kernel
    exact of_decide_eq_true (everyOk check _ hi)
  have eq : R.spent i=(D*(R.p₀-1)+1)*i := by
    clear hi
    induction i with
    | zero => rw [spent,Nat.mul_zero]
    | succ i ih => rw [spent,expense,if_neg s,ih,Nat.mul_succ]
  rw [eq,Δ,if_neg s]
  rw [cutoff,if_neg s] at hi
  exact Nat.mul_lt_mul_of_pos_left hi (by omega)

theorem slowAt {Q i x : Nat} (hq : R.EqD Q 1) (hx : x<R.P)
    (hi : i<R.cutoff) (phase : R.EqD x ((Q+i:Nat):Int)) :
    R.F x ≤ x+R.s i+R.expense i := by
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
  unfold F expense
  split
  next e =>
    rw [cutoff,if_pos e] at hi
    have bs : b=6 := by rw [R.base,e]
    have eq := R.ds_eq i (by rw [bs];omega)
    rw [bs] at eq
    rw [eq]
    obtain ⟨m,h⟩ := a
    rw [e] at h c
    rw [p₀,if_pos e] at c
    omega
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem delayed {l t Q : Nat} {v : Nat → Nat}
    (hq : R.EqD Q 1) (cost : ∀ j<Q, R.s (Q+j)=1+R.s j)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v)
    (init : v l ≤ R.trapH) (prior : l≤Q → v Q+R.Δ≤R.P)
    (i : Nat) (u : i≤Q) (low : l≤Q+i) (high : Q+i≤t) (atP : R.P≤v (Q+i)) :
    R.cutoff≤i := by
  have f : R.trapH+R.Δ≤R.P := by have := R.gapSize;omega
  have aux (j : Nat) (hj : j≤i) (a : l≤Q+j) (sm : j<R.cutoff) :
      v (Q+j)+R.Δ ≤ R.P+R.spent j := by
    induction j with
    | zero => rw [Nat.add_zero,spent,Nat.add_zero];exact prior a
    | succ j ih =>
      by_cases first : l=Q+(j+1)
      · rw [← first];omega
      have h := ih (by omega) (by omega) (by omega)
      have m := R.smallSpend j (by omega)
      have bnd := R.slowAt hq (by omega : v (Q+j)<R.P) (by omega : j<R.cutoff)
        (ph (Q+j) (by omega) (by omega))
      have e := flow (Q+j) (by omega) (by omega)
      rw [cost j (by omega)] at e
      rw [← Nat.add_assoc,spent]
      omega
  by_cases h : i<R.cutoff
  · have := aux _ (by omega) low h
    have := R.smallSpend i h
    omega
  omega

end ZeroCycle.Short.Radix

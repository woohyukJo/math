import ZeroCycle.Short.LagWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Eligible sources in the aligned comparison must match the clock. -/
def Eligible (flag : Bool) (e c i x : Nat) :=
  flag=true → R.EqD x ((i:Int)+c+1-e)

def Advance (f : Nat → Nat → Prop) (flag : Bool) (e c i : Nat) :=
  ∀ x, f i x → R.Eligible flag e c i x → ∀ y,
    y+R.s i+c=R.F x+e → f (i+1) y

def Cycle (H U N : Nat) (flag : Bool) :=
  ∀ c : Nat, ∃ f : Nat → Nat → Prop,
    (∀ i, i≤N → ∀ x≤H, f i x) ∧
    (∀ i, i≤N → ∀ x, f i x → x≤U) ∧
    (∀ x, f N x → x≤H) ∧
    ∀ i<N, R.Advance f flag 0 c i

def Orbit (H U e c a : Nat) (flag : Bool) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧ R.Advance f flag e c i

def Fwd (H U : Nat) := ∀ c, R.Orbit H U 0 c 0 true
def Late (H U a : Nat) := R.Orbit H U 1 0 a true
def LateAligned (H U a : Nat) := R.Orbit H U 1 0 a true

theorem nextPhase {i x y c : Nat} (p : R.EqD x ((i:Int)+c+1))
    (h : y+R.s i+c=R.F x) : R.EqD y (((i+1:Nat):Int)+c+1) := by
  obtain ⟨m,e⟩ := p
  obtain ⟨r,f⟩ := R.sDiff x
  obtain ⟨q,g⟩ := R.sDiff i
  unfold F at h
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

theorem cycleOfWord {H U N : Nat} {flag : Bool} (le : H ≤ U) (h : R.Word H U N flag) : R.Cycle H U N flag := by
  intro c
  let f := fun i x => x≤H ∨ ∃ (l : Nat) (v : Nat → Nat), l≤i ∧ v l≤H ∧ R.Flow c l i v ∧
      (flag=true → R.Aligned c l i v) ∧ v i=x
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i _ x hx
    exact .inl hx
  · intro i hi x hx
    rcases hx with s|hx
    · exact Nat.le_trans s (by omega)

    obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := hx
    exact (h c _ _ _ hl hi hv tr phase).1
  · intro x hx
    rcases hx with l|hx
    · exact l
    obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := hx
    exact (h c _ _ _ hl (by omega) hv tr phase).2 rfl
  intro i hi x hx eligible y step
  apply Or.inr
  have old : ∃ (l : Nat) (v : Nat → Nat), l≤i ∧ v l≤H ∧ R.Flow c l i v ∧
      (flag=true → R.Aligned c l i v) ∧ v i=x := by
    rcases hx with l|r
    · exact ⟨i,fun _ => x,by omega,l,fun _ _ _ => by omega,
        fun hf j hj hu => by
          rw [show j=i by omega]
          have t := eligible hf
          simpa using t,rfl⟩
    exact r
  obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := old
  let w := fun j => if j=i+1 then y else v j
  refine ⟨l,w,by omega,by unfold w;rw [if_neg (by omega : l≠i+1)];exact hv,?_,?_,by simp [w]⟩
  · intro j hj hu
    by_cases p : j=i
    · subst j
      simp [w]
      rw [Nat.add_zero] at step
      exact step
    unfold w
    rw [if_neg (by omega : j+1≠i+1),if_neg (by omega : j≠i+1)]
    exact tr _ hj (by omega)
  intro hf j hj hu
  by_cases p : j=i+1
  · subst j
    rw [show w (i+1)=y by simp [w]]
    exact R.nextPhase (phase hf _ hl (by omega)) step
  unfold w
  rw [if_neg p]
  exact phase hf _ hj (by omega)

end ZeroCycle.Short.Radix

import ZeroCycle.Short.Segment
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem blocks {e l t : Nat} {v : Nat → Nat} (he : e≤1) (tr : R.Part e 0 l t v)
    (init : v l≤R.H)
    (first : ∀ j, l≤j → j≤t → j≤R.B → v j≤2*R.B ∧
      (j=R.B → v j≤R.B+1 ∧ (e=1 → v j≤R.H)))
    (le : l≤t) (endp : t≤b^4) :
    v t≤2*R.B ∧ (t=b^4 → v t≤R.H) := by
  have size := R.size
  have d := R.low
  have base := R.base
  have aux (q j : Nat) (hq : q≤D) (lj : l≤j) (jt : j≤t) (uj : j≤(q+1)*R.B) :
      v j≤2*R.B ∧ (j=(q+1)*R.B → v j≤R.B+1 ∧ (q=D ∨ q=0 ∧ e=1 → v j≤R.H)) := by
    induction q generalizing j with
    | zero =>
      rw [Nat.zero_add,Nat.one_mul] at uj ⊢
      have := first j lj jt uj
      omega
    | succ q ih =>
      let m := q+1
      change m≤D at hq
      change j≤(m+1)*R.B at uj
      change _ ∧ (j=(m+1)*R.B → v j≤R.B+1 ∧ (m=D ∨ m=0 ∧ e=1 → v j≤R.H))
      have mi : m=q+1 := rfl
      let a := m*R.B
      have lim : (m+1)*R.B=a+R.B := Nat.succ_mul _ _
      by_cases low : j<a
      · have z := ih j (by omega) lj jt (Nat.le_of_lt low)
        omega
      let w := fun i => v (a+i)
      have len : j-a≤R.B := by omega
      have start : w (l-a)≤R.H ∨ l-a=0 ∧ e<m ∧ w (l-a)≤R.B+1 := by
        unfold w
        by_cases ll : a≤l
        · rw [Nat.add_sub_of_le ll];omega
        rw [show l-a=0 by omega,Nat.add_zero]
        have z := ih a (by omega) (by omega) (by omega) (Nat.le_refl _)
        change _ ∧ (a=a → _ ∧ _) at z
        have u := z.2 rfl
        omega
      have cost (i : Nat) (hi : i<R.B) : R.s (a+i)=m+R.s i := by
        have c := R.prefixSum m 3 i hi
        rw [R.small m (by omega)] at c
        exact c
      have s : R.Part 0 (m-e) (l-a) (j-a) w := by
        constructor
        · intro i li ui
          have p := tr.phase (a+i) (by omega) (by omega)
          obtain ⟨z,g⟩ := p
          obtain ⟨n,t⟩ := R.digitPhase a
          have r := cost 0 (by have := R.Blarge;have := R.squareLarge;omega)
          rw [Nat.add_zero,R.s_zero] at r
          unfold w
          exact ⟨n+z,by rw [Int.mul_add];omega⟩
        intro i li ui
        have step := tr.step (a+i) (by omega) (by omega)
        rw [cost _ (by omega)] at step
        unfold w
        rw [← Nat.add_assoc]
        omega
      have z := R.partBlock (by omega : e≤1) (by omega : e≤m) hq s (by omega) len start
      unfold w at z
      rw [Nat.add_sub_of_le (by omega : a≤j)] at z
      omega
  have p := R.Lmul
  have h : b^4=(D+1)*R.B := by rw [← base];exact p
  have := aux D t (by omega) le (by omega) (by omega)
  omega

theorem lagWord {l t : Nat} {v : Nat → Nat} (tr : R.Diagonal l t v)
    (al : R.InPhase l t v) (init : v l≤R.H)
    (kind : (∀ i, l≤i → i≤t → v i<i) ∨ (R.cutoff≤l ∧ v l≤D*R.p₀))
    (le : l≤t) (endp : t≤b^4) :
    v t≤2*R.B ∧ (t=b^4 → v t≤R.H) := by
  have p : R.Part 1 0 l t v := by
    constructor
    · intro i li ui;simpa using al i li (Nat.le_of_lt ui)
    intro i li ui;have := tr i li ui;omega
  apply R.blocks (by decide) p init _ le endp
  intro j lj jt u
  have s : R.Part 1 0 l j v :=
    ⟨fun i a g => p.phase i a (by omega),fun i a g => p.step i a (by omega)⟩
  have size := R.size
  rcases kind with strict|late
  · have h := R.compare s lj u (Nat.zero_le _) init (by omega) (by decide)
      (by
        intro _ i a g
        have := (al _ a (by omega)).symm.step (by have := strict _ a (by omega);omega)
        omega) size.2.2.1 R.inputs.lag
    omega
  have h := R.compare s lj u late.1 late.2 (by omega) (by decide) (by simp) size.2.2.1 R.inputs.late
  omega

theorem smallWord : R.Word R.H (2*R.B) (b^4) true := by
  intro c l t v le endp init flow phase
  have p : R.Part 0 (0+c) l t v := by
    constructor
    · intro i a g;simpa using phase rfl i a (Nat.le_of_lt g)
    intro i a g;have := flow _ a g;omega
  have shift := p.shift
  have sz := R.size
  have small (j : Nat) (lo : l≤j) (hi : j≤t) (short : j+c≤b^4) :
      v j≤2*R.B ∧ (j+c=b^4 → v j≤R.H) := by
    let w := fun i => v (i-c)
    have tr : R.Part 0 0 (l+c) (j+c) w :=
      ⟨fun i a g => shift.phase i a (by omega),fun i a g => shift.step i a (by omega)⟩
    have h : w (l+c)≤R.H := by unfold w;rwa [Nat.add_sub_cancel]
    have q := R.blocks (by decide) tr h (by
      intro i li ui lt
      have s : R.Part 0 0 (l+c) i w :=
        ⟨fun u a g => tr.phase u a (by omega),fun u a g => tr.step u a (by omega)⟩
      have := R.compare s li lt (Nat.zero_le _) h (by omega) (by decide) (by simp)
        sz.2.2.1 R.inputs.start
      omega) (by omega) short
    unfold w at q
    rw [Nat.add_sub_cancel] at q
    exact q
  by_cases early : t+c≤b^4
  · have := small t le (by omega) early;omega
  have close (i : Nat) (hi : l≤i) (hu : i≤t) (e : b^4≤i+c) : v i≤R.H := by
    induction hi with
    | refl => exact init
    | @step i hi ih =>
      change l≤i at hi
      change v (i+1)≤_
      by_cases q : b^4≤i+c
      · have m := ih (by omega) q
        have w := R.lowDigits 4 _ (show v i<b^4 by omega)
        have g := R.complement 4 i (by omega)
        have := R.s_self (b^4-1-i)
        have := flow i hi hu
        unfold F at *
        omega
      exact (small (i+1) (by omega) hu (by omega)).2 (by omega)
  have := close _ le (by omega) (by omega)
  omega

end ZeroCycle.Short.Radix

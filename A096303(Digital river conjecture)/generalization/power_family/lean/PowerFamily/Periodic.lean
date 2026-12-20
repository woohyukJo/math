import PowerFamily.Support
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Periodic (H U e c a p : Nat) (flag : Bool) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a≤i →
    (∀ x≤H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧ R.Advance f flag e c i ∧
      (i%b^p=0 → ∀ x, f i x → x ≤ H)

theorem periodic {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/b^p)) : R.Periodic H U e c a p flag := by
  let N := b^p
  let f (i : Nat) := Classical.choose (cy (c+R.s (i/N)-e))
  have spec (i : Nat) := Classical.choose_spec (cy (c+R.s (i/N)-e))
  have np : 0<N := R.pow_pos p
  refine ⟨fun i x => f i (i%N) x ∧ (i%N=0 → x≤H),?_⟩
  intro i hi
  have h := spec i
  have m := Nat.mod_lt i np
  refine ⟨fun x l => ⟨h.1 _ (Nat.le_of_lt m) _ l,fun _ => l⟩,
    fun x l => h.2.1 _ (Nat.le_of_lt m) _ l.1,?_,fun e x l => l.2 e⟩
  intro x hx el y eq
  have d := R.prefixSum (i/N) p (i%N) m
  change R.s (i/N*N+i%N)=_ at d
  rw [Nat.mul_comm,Nat.div_add_mod] at d
  have hc : e ≤ R.s (i/N) := ha i hi
  have ready : R.Eligible flag 0 (c+R.s (i/N)-e) (i%N) x := by
    intro hf
    obtain ⟨j,t⟩ := el hf
    obtain ⟨u,q⟩ := R.sDiff i
    obtain ⟨w,z⟩ := R.sDiff (i%N)
    exact ⟨j+w-u,by rw [Int.mul_sub,Int.mul_add];omega⟩
  have l := h.2.2.2 (i%N) m x hx.1 ready y (by omega)
  by_cases last : i%N+1=N
  · rw [last] at l
    have := h.2.2.1 _ l
    exact ⟨(spec (i+1)).1 ((i+1)%N) (Nat.le_of_lt (Nat.mod_lt _ np)) _ this,fun _ => this⟩
  have dv : (i+1)/N=i/N := by
    have e1 := Nat.div_add_mod i N
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le np).mpr (by rw [Nat.mul_comm]; omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul np).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have r : (i+1)%N=i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  refine ⟨?_,fun e => by rw [r] at e; omega⟩
  change f (i+1) ((i+1)%N) y
  dsimp only [f]
  rw [dv,r]
  exact l

theorem cycleOrbit {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/b^p)) : R.Orbit H U e c a flag := by
  obtain ⟨f,hf⟩ := R.periodic cy e c a ha
  exact ⟨f,fun i h => ⟨(hf i h).1,(hf i h).2.1,(hf i h).2.2.1⟩⟩

theorem lateCycle {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (b^p) flag) (c : Nat) :
    R.Orbit H U 1 c (b^p) flag := by
  apply R.cycleOrbit cy
  intro i hi
  exact R.s_pos _ ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))

theorem starCycle : R.Cycle R.floor (2*R.B) (b^4) false := by
  apply R.cycleOfWord _ (R.smallWord (.inl ⟨rfl,rfl⟩))
  have := R.Blarge
  have := R.floorGrowth
  omega

theorem Hcycle : R.Cycle R.H (2*R.B) (b^4) true := by
  apply R.cycleOfWord _ (R.smallWord (.inr ⟨rfl,rfl⟩))
  have := R.Blarge
  have := R.Hbounds
  omega

theorem Hlate : R.LateAligned R.H (2*R.B) (b^4) := R.lateCycle R.Hcycle 0

theorem Hforward (c : Nat) : R.Orbit R.H (2*R.B) 0 c 0 true :=
  R.cycleOrbit R.Hcycle 0 c 0 (fun _ _ => Nat.zero_le _)

end PowerFamily.Radix

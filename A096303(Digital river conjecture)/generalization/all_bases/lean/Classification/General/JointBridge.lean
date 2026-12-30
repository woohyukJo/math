import Classification.General.EarlyRectangle
import Classification.General.FlexiblePlacement

/-! A single placement can join a finite family on many cycles at once.
All offsets are fixed before the two prefixes are chosen. This is the
inner bridge needed in FastPlacement, Sections 2 and 3. -/

namespace Classification.General

variable {b m M α q e : Nat} {A : Int} {τ w ζ : Fin M → Nat}

private theorem pick_eq {P Q : Nat → Prop} (h : P = Q) (hp : ∃ x, P x) (hq : ∃ x, Q x) :
    Classical.choose hp = Classical.choose hq := by cases h; rfl

/-- Give all members of one label the same target. There is no need to
enumerate the cycles or compute their periods. -/
theorem joint_keys (hm : m%2 = 1) (ζ : Fin M → Nat) :
    ∃ (η k : Fin M → Nat), (∀ i, LeastKey m (η i) (ζ i) (k i)) ∧ (∀ i, k i ≤ m) ∧
      (∀ i j, SameCycle m (ζ i) (ζ j) → η i = η j) ∧
      (∀ i j, ζ i % m = ζ j % m → k i = k j) := by
  have existsRep (i) : ∃ v, SameCycle m (ζ i) v := ⟨_,SameCycle.refl _ _⟩
  let η := fun i => Classical.choose (existsRep i)
  have same (i j) (h : SameCycle m (ζ i) (ζ j)) : η i = η j := by
    apply pick_eq
    exact funext fun v => propext ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have orbit (i) : SameCycle m (ζ i) (η i) := Classical.choose_spec (existsRep i)
  let k := fun i => firstKey m (η i) (ζ i) m
  have key (i) : LeastKey m (η i) (ζ i) (k i) ∧ k i ≤ m :=
    firstKey_spec ((orbit i).power hm)
  exact ⟨η,k,fun i => (key i).1,fun i => (key i).2,same,fun i j he =>
    (key i).1.eq_of_mod (key j).1 he (by rw [same i j (SameCycle.of_mod he)])⟩

/-- The offsets measured from Y belong to the low field and are constant
on labels. Their common translation is U b^Λ. -/
structure JointWindow (b e P Y n m : Nat) (A : Int)
    {M : Nat} (τ w k z : Fin M → Nat) : Prop where
  width : ∀ i, z i < P
  inputs : ∀ i, τ i < P ∧ w i < P
  actual : ∀ i, term b e (Y-τ i*P-1-w i) (n+k i) = Y+z i
  merge : ∀ i j, SameCycle m (entryPhase m A (τ i) (w i)) (entryPhase m A (τ j) (w j)) →
    z i = z j

/-- One inner bridge works with arbitrary later choices of both prefixes.
The prescribed digit sums can exceed arbitrary lower bounds. The common
iteration count and the phase corrections are fixed at the outset. -/
theorem joint_bridge (hb : 3 ≤ b) (e : Nat) (A : Int)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (L₁ L₂ : Nat)
    (hq : 4*M+4 ≤ b^q) (ht : ∀ i, 1 ≤ τ i ∧ τ i+4*M+4 ≤ b^q)
    (w : Fin M → Nat) :
    ∃ (k : Fin M → Nat) (d0 Λ E σ H0 : Nat),
      (∀ i, 1 ≤ k i ∧ k i ≤ m) ∧ L₁ < σ ∧ L₂ < d0-e ∧
      E%(b-1) = σ%(b-1) ∧ ((d0 : Int)+A)%↑(b-1 : Nat) = (2 : Int)%↑(b-1 : Nat) ∧
      ∀ h U V θ : Nat, H0 < h → (b-1)*h+E = U*b^Λ → ¬ b ∣ U → digits b U = σ →
        0 < V → ¬ b ∣ V → e+digits b V = d0 → 0 < θ →
        (d0 : Int)+↑((b-1)*θ)+↑((b-1)*h)+A = ↑(b^h : Nat)+1 →
        ∃ z, JointWindow b e (b^h) (V*b^θ*b^(h+h)) (bridgeLength b α M q m) m A τ w k z := by
  let ζ := fun i => entryPhase m A (τ i) (w i)
  let K := m+2
  let J := (q+1)*K+α+4*M+4
  let n := b^(q+1)-1
  have hd : m ∣ b-1 := hD ▸ Nat.dvd_mul_left _ _
  have hp : 1 ≤ b^(q+1) := Nat.pow_pos (by omega)
  have hn : n = b*b^q-1 := by unfold n; rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨η,k,keys,bounds,same,coherent⟩ := joint_keys hm ζ
  have hK (i) : k i < K := by have := bounds i; unfold K; omega
  have hJ : K+α ≤ J := by unfold J; rw [Nat.succ_mul]; omega
  have fit : (q+1)*K < J := by unfold J; omega
  obtain ⟨d0,R,big,S⟩ := placement_seed_large hb e L₂ A
  obtain ⟨y,L,c,prepared⟩ := ready_compatible S hd hm rfl hn hq ht
    (fun i => entryPhase_eq (by omega : 0 < m) A (τ i) (w i))
    (fun i => (keys i).pos) coherent hK
  have pos (i : Fin M) : 0 < K-k i ∧ K-k i+k i=K := by have := hK i; omega
  obtain ⟨d,limit,T,χ,large,congrD,hT,join,pack⟩ :=
    prepared.pack S hD hm (by unfold J; omega : 4*M ≤ J) hJ rfl fit pos η
      (fun i => (keys i).hit) L₁
  obtain ⟨Λ,W,v,Z,l,E,hl,hΛ,_,hmod,H0,place⟩ :=
    S.prepare_free n d (by omega) congrD T hT.1 hT.2 limit
  obtain ⟨t0,bt⟩ := fin_bound τ
  obtain ⟨w0,bw⟩ := fin_bound w
  refine ⟨k,d0,Λ,E,d-d0,H0+t0+w0,fun i => ⟨(keys i).pos,bounds i⟩,
    by omega,big,hmod,S.padding,?_⟩
  intro h U V θ hh eq hu hs hv hv' he hθ balance
  have B := place h U V θ (by omega) eq hu hs hv hv' he hθ balance
  have cap := pow_grows B.base h
  have inputs (i) : τ i < b^h ∧ w i < b^h := by have := bt i; have := bw i; omega
  refine ⟨fun i => U*b^Λ+χ i, ?_,inputs,?_,?_⟩
  · intro i
    have s := Nat.lt_trans (Nat.lt_of_le_of_lt (pack.small i) hΛ) (pow_grows B.base Λ)
    have room := B.room
    omega
  · intro i
    have heq := pack.run hl hΛ B i (inputs i).1 (inputs i).2
    unfold n at heq
    rw [Nat.sub_add_cancel hp, Nat.add_assoc _ (U*b^Λ)] at heq
    exact heq
  · intro i j ij
    exact congrArg (U*b^Λ+·) (join i j (by rw [same i j ij]))

end Classification.General

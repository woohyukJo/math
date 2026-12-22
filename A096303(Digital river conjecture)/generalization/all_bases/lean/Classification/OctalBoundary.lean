import Classification.OctalTrial

namespace Classification.Octal.Ascend
variable {a c C K i x y r : Nat}

/-- Actual nonnegative comparison path, with no restriction on clock or level. -/
inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x) : Path c i x i x
  | step {i x y j z} (eq : y+O.s i=x+O.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

def Reaches64 (c C i x : Nat) :=
  ∃ j y, j≤C+64 ∧ C+64≤y ∧ Path c (C+i) (C+x) j y

/-- K is the digit weight lost on carrying into C. -/
structure Boundary (C K : Nat) : Prop where
  above : ∀ x<64, O.s (C+x)=O.s C+O.s x
  room : 14≤K → 64≤C
  below : 14≤K → ∀ r<64, O.s (C-1-r)+O.s r+1=O.s C+K
  multiple : K%7=0

theorem zero : Boundary 0 0 := by
  refine ⟨?_,by omega,by intro;omega,by decide⟩
  intro x _
  rw [Nat.zero_add,O.s_zero,Nat.zero_add]

theorem boundary (align : 64 ∣ C) (pos : 0<C) (drop : O.s (C-1)+1=O.s C+K) :
    Boundary C K := by
  obtain ⟨q,eq⟩ := align
  have high : 64≤C := by omega
  refine ⟨?_,fun _ => high,?_,?_⟩
  · intro x hx
    have g : O.s (q*64+x)=O.s q+O.s x := O.prefixSum q 2 _ hx
    have h : O.s (q*64+0)=O.s q+O.s 0 := O.prefixSum q 2 _ (by decide)
    rw [Nat.add_zero,O.s_zero,Nat.add_zero] at h
    rw [show C=q*64 by omega,h,g]
  · intro _ r hr
    have h (z : Nat) (hz : z<64) : O.s (C-1-z)+O.s z=O.s (q-1)+14 := by
      have g : O.s (63-z)+O.s z=14 := O.complement 2 _ hz
      have f : O.s ((q-1)*64+(63-z))=O.s (q-1)+O.s (63-z) :=
        O.prefixSum (q-1) 2 _ (by change _<64;omega)
      rw [show C-1-z=(q-1)*64+(63-z) by omega,f,Nat.add_assoc,g]
    have e := h 0 (by decide)
    rw [Nat.sub_zero,O.s_zero] at e
    have := h r hr
    omega
  have := residue C
  have := residue (C-1)
  omega

theorem label (base : Case a c) :
    allowed a c i x=true ↔ physicalLabel c i x=(if a=1 then 3 else 1) := by
  unfold allowed physicalLabel octLabel
  rcases base.base with rfl|rfl <;>
    simp only [if_true,if_false,show ¬(2:Nat)=1 by decide,Bool.or_eq_true,beq_iff_eq] <;>
    split <;> first | omega | (split <;> omega)

theorem double (base : Case a c) {j : Nat} (ph : allowed a c i x=true)
    (eq : (j+1+6*(y+c))%7=(2*(i+1+6*(x+c)))%7) : allowed a c j y=true := by
  rw [label base] at ph ⊢
  unfold physicalLabel at *
  rw [eq,← Nat.mul_mod_mod]
  exact (table8.stable ⟨_,Nat.mod_lt _ (by decide : 0<7)⟩).trans ph

theorem nextPhase (base : Case a c) (ph : allowed a c i x=true)
    (eq : y+O.s i=x+O.s x+c) : allowed a c (i+1) y=true := by
  apply double base ph
  have := residue x
  have := residue i
  omega

theorem repairPhase (base : Case a c) (ph : allowed a c i x=true)
    (eq : x+O.s x+c+1+r=O.s i) (carry : K%7=0)
    (e : y+r+O.s r+O.s (i+1)+2=K+c) : allowed a c (i+2) y=true := by
  let z := 7*(r+1)-1-r
  have hp : allowed a c (i+1) z=true := by
    apply double base ph
    have := residue x
    have := residue i
    unfold z;omega
  apply double base hp
  have := residue r
  have := residue (i+1)
  unfold z;omega

end Classification.Octal.Ascend

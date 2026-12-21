import Classification.Basin

namespace Classification

/-- The two forward doubling orbits intersect modulo m. -/
def SameCycle (m u v : Nat) := ∃ i j : Nat, (2^i*u)%m=(2^j*v)%m

/-- The orbit classification at one drift. -/
def ExactCycles (b m d : Nat) := ∀ x y, Permitted d x → Permitted d y →
  (Meet b d x y ↔ SameCycle m (x+d) (y+d))

/-- Only identical, nonzero residues modulo the full digit modulus. -/
def EqualResidue (b d : Nat) := ∀ x y, Permitted d x → Permitted d y →
  (x+d)%(b-1)=(y+d)%(b-1) → (x+d)%(b-1)≠0 → Meet b d x y

variable {b m a d x y : Nat}

theorem term_add (b d x n k : Nat) :
    term b d x (n+k) = term b d (term b d x n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,term,term,ih]

theorem permittedTerm (hp : Permitted d x) (b i : Nat) : Permitted d (term b d x i) := by
  induction i with
  | zero => exact hp
  | succ i ih => unfold Permitted at *; rw [term,step]; omega

theorem Meet.lift {i j : Nat} (h : Meet b d (term b d x i) (term b d y j)) :
    Meet b d x y := by
  obtain ⟨k,l,e⟩ := h
  exact ⟨i+k,j+l,by rw [term_add,term_add b d y,e]⟩

theorem Meet.cycle (h : Meet b d x y) (hb : 2≤b) (hm : m ∣ b-1) :
    SameCycle m (x+d) (y+d) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨i,j,?_⟩
  rw [← Nat.mod_mod_of_dvd _ hm,← shifted hb,e,shifted hb,Nat.mod_mod_of_dvd _ hm]

/-- Any common phase modulo m lifts to an identical residue modulo 2^a*m,
    by taking a further a steps on both sides. -/
theorem SameCycle.align (h : SameCycle m (x+d) (y+d)) (hb : 2≤b)
    (hf : b-1=2^a*m) :
    ∃ i j, (term b d x i+d)%(b-1)=(term b d y j+d)%(b-1) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨a+i,a+j,?_⟩
  rw [shifted hb,shifted hb,hf,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,e]

theorem equalResidue_iff (hb : 2≤b) (hf : b-1=2^a*m) :
    ExactCycles b m d ↔ EqualResidue b d := by
  have dvd : m ∣ b-1 := hf ▸ Nat.dvd_mul_left _ _
  constructor
  · intro h x y hx hy he _
    apply (h x y hx hy).mpr
    refine ⟨0,0,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,← Nat.mod_mod_of_dvd _ dvd,he,
      Nat.mod_mod_of_dvd _ dvd]
  intro h x y hx hy
  refine ⟨fun e => e.cycle hb dvd,fun c => ?_⟩
  obtain ⟨i,j,e⟩ := c.align hb hf
  apply Meet.lift (i:=i) (j:=j)
  have p := permittedTerm hx b i
  have q := permittedTerm hy b j
  by_cases z : (term b d x i+d)%(b-1)=0
  · exact aligned b hb d _ _ p q (Nat.dvd_of_mod_eq_zero z) (Nat.dvd_of_mod_eq_zero (e.symm.trans z))
  exact h _ _ p q e z

end Classification

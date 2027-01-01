import Classification.General.RadixBack

/-! The two-digit inverse update. The quotient and remainder of the new deficit force a unique move whenever the inverse exists. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R a f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

theorem residues (b n x : Nat) (pos : 1≤x) (limit : n≤b)
    (mod : x%b=n%b) : ∃ j, x=n+b*j := by
  have low : n≤x := by
    apply Nat.le_of_not_gt
    intro h
    rw [Nat.mod_eq_of_lt (by omega : x<b)] at mod
    rcases Nat.eq_or_lt_of_le limit with eq|lt
    · rw [eq,Nat.mod_self] at mod;omega
    rw [Nat.mod_eq_of_lt lt] at mod;omega
  have e := Nat.mod_add_div x b
  have v := Nat.mod_add_div n b
  rw [mod] at e
  exact ⟨x/b-n/b,by rw [Nat.mul_sub];omega⟩

theorem carry (hb : 257≤b) (limit : a+j≤b-1)
    (fd : 1≤d ∧ d<b-1)
    (first : State b a j f v z) (next : (b-1)*w+(d+d)=(b-1)*z+f)
    (small : x<b^2)
    (step : x+digits b x=v+(b-1)+a+(j+1))
    (mod : (x+d)%(b-1)=(j+a)%(b-1)) :
    ∃ k, State b a (j+1) d x (w+k) ∧ ((d<w ∧ k=0) ∨ (w<d ∧ k=1)) := by
  let q := x/b
  let r := x%b
  have ql : q<b := (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by rwa [← Nat.pow_two])
  have rl : r<b := Nat.mod_lt _ (by omega)
  have decomp : b*q+r=x := Nat.div_add_mod x b
  have base : 2≤b := by omega
  have digit : digits b x=q+r := by
    rw [← decomp,digits_digit base _ _ rl,digits_small base _ ql]
  have phase : (q+r+d)%(b-1)=(j+a)%(b-1) := by
    rw [← digit,← Nat.mod_add_mod,digits_mod base,Nat.mod_add_mod,mod]
  obtain ⟨k,shift⟩ := residues _ _ _ (by omega) (by omega) phase
  have repr (u : Nat) : b*u=(b-1)*u+u := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  have eq : q+2*k+w=j+a+1 := by
    unfold State at first
    rw [repr (j+a)] at first
    rw [repr q] at decomp
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<b-1)
    rw [Nat.mul_add _ _ w,Nat.mul_add _ q,Nat.mul_left_comm _ 2,
      Nat.mul_succ];omega
  have val : b*k=(b-1)*k+k := repr _
  have choice : (d<w ∧ k=0) ∨ (w<d ∧ k=1) := by
    have le : k≤1 := by
      apply Nat.le_of_not_gt
      intro large
      have more := Nat.mul_le_mul_left b (by omega : 2≤k)
      rw [Nat.mul_two] at more
      omega
    by_cases zero : k=0
    · rw [zero,Nat.mul_zero] at shift;omega
    have := Nat.mul_le_mul_left b (by omega : 1≤k)
    rw [Nat.mul_one] at this;omega
  refine ⟨k,?_,choice⟩
  unfold State
  rw [Nat.mul_add (b-1) w,show j+1+a=j+a+1 by omega,repr (j+a+1),Nat.mul_succ]
  rw [repr q] at decomp
  have same := congrArg (fun t => (b-1)*t) eq
  dsimp only at same
  rw [Nat.mul_add _ _ w,Nat.mul_add _ q,Nat.mul_left_comm _ 2,Nat.mul_succ] at same
  omega

end Classification.General.Radix

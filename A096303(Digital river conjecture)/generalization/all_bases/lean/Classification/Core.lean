import Classification.Statement
namespace Classification

theorem digits_zero (b : Nat) : digits b 0=0 := by rw [digits,dif_neg (by omega)]

theorem digits_eq {b : Nat} (hb : 2≤b) (x : Nat) :
    digits b x=digits b (x/b)+x%b := by
  by_cases e : x=0
  · simp [e,digits_zero]
  rw [digits,dif_pos (by omega)]

theorem digits_unique {b : Nat} (hb : 2≤b) {s : Nat → Nat}
    (zero : s 0=0) (div : ∀ x, s x=s (x/b)+x%b) : digits b=s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · rw [e,digits_zero,zero]
    rw [digits_eq hb,ih (x/b) (Nat.div_lt_self (by omega) hb),← div]

theorem term_eq {b : Nat} (hb : 2≤b) {s : Nat → Nat} {d : Nat}
    (zero : s 0=0) (div : ∀ x, s x=s (x/b)+x%b)
    {f : Nat → Nat} (fn : ∀ x, f x=x+s x+d)
    {it : Nat → Nat → Nat} (ini : ∀ x, it 0 x=x)
    (next : ∀ n x, it (n+1) x=f (it n x)) (x n : Nat) :
    term b d x n=it n x := by
  induction n with
  | zero => exact (ini x).symm
  | succ n ih => rw [term,step,ih,next,fn,digits_unique hb zero div]

theorem digits_mod {b : Nat} (hb : 2≤b) (x : Nat) : digits b x%(b-1)=x%(b-1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · simp [e,digits_zero]
    rw [digits_eq hb,← Nat.mod_add_mod,ih _ (Nat.div_lt_self (by omega) hb),Nat.mod_add_mod]
    have h : x=(b-1)*(x/b)+(x/b+x%b) := by
      have := Nat.div_add_mod x b
      rw [← Nat.add_assoc,← Nat.succ_mul,show (b-1).succ=b by omega]
      exact this.symm
    conv => rhs; arg 1; rw [h]
    rw [Nat.add_mod ((b-1)*(x/b)),Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

theorem shifted {b : Nat} (hb : 2≤b) (d x n : Nat) :
    (term b d x n+d)%(b-1)=(2^n*(x+d))%(b-1) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,step,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc,← Nat.mul_mod_mod,← ih,Nat.mul_mod_mod]
    let y := term b d x n
    have e : (y+digits b y)%(b-1)=(y+y)%(b-1) := by
      rw [← Nat.add_mod_mod,digits_mod hb,Nat.add_mod_mod]
    rw [show 2*(term b d x n+d)=y+y+d+d by unfold y;omega,
      Nat.add_assoc _ d d,Nat.add_assoc (y+y) d d,← Nat.mod_add_mod,e,Nat.mod_add_mod]

theorem divisor {m j : Nat} (h : m ∣ 2^j) : ∃ a : Nat, m=2^a := by
  induction j generalizing m with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ j ih =>
    obtain ⟨z,t⟩ := h
    rw [Nat.pow_succ] at t
    by_cases e : m%2=0
    · have g : 2^j=(m/2)*z := by
        have a : m*z=2*(m/2*z) := by rw [← Nat.mul_assoc,show 2*(m/2)=m by omega]
        omega
      obtain ⟨a,u⟩ := ih (m:=m/2) ⟨z,g⟩
      exact ⟨a+1,by rw [Nat.pow_succ];omega⟩
    have p : z%2=0 := by
      have r := Nat.mul_mod m z 2
      rw [← t,show m%2=1 by omega,Nat.one_mul] at r
      omega
    apply ih
    refine ⟨z/2,?_⟩
    have a : m*z=m*(z/2)*2 := by rw [Nat.mul_assoc,show z/2*2=z by omega]
    omega

theorem necessary {b d : Nat} (hb : 2≤b) (h : Universal b d) : ∃ a : Nat, b=2^a+1 := by
  let M := (b-1)*(d+1)
  let x := M-d
  have p : d+1≤M := Nat.le_mul_of_pos_left _ (by omega)
  have e : x+d=M := by unfold x;omega
  obtain ⟨i,j,u⟩ := h x (x+1) (.inr (by omega)) (.inr (by omega))
  have t := shifted hb d x i
  rw [u,shifted hb,e,show x+1+d=M+1 by omega,Nat.mul_add,Nat.mul_one] at t
  have z (n : Nat) : (2^n*M)%(b-1)=0 := by
    unfold M
    rw [Nat.mul_left_comm,Nat.mul_mod_right]
  rw [Nat.add_mod,z,z,Nat.zero_add,Nat.mod_mod] at t
  obtain ⟨a,u⟩ := divisor (Nat.dvd_of_mod_eq_zero t)
  exact ⟨a,by omega⟩

end Classification

import Classification.Six.Signed.Phase

namespace Classification.Six.Signed

/-- Complementation below a multiple of a power splits off the k
    suffix digits. The quotient and its partner are treated separately. -/
private theorem reflectDigits {k a x : Nat} (lt : x<a*6^k) :
    R.s (a*6^k-1-x)+R.s x=5*k+R.s (a-1-x/6^k)+R.s (x/6^k) := by
  let q := x/6^k
  let u := x%6^k
  have pos : 0<6^k := R.pow_pos _
  have small : q<a := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have rem : u<6^k := Nat.mod_lt _ pos
  have eq : q*6^k+u=x := by unfold q u;rw [Nat.mul_comm,Nat.div_add_mod]
  have total : (a-1-q)*6^k+q*6^k+6^k=a*6^k := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-q+q).succ=a by omega]
  have lo : R.s x=R.s q+R.s u := by rw [← eq];exact R.prefixSum q k u rem
  have hi : R.s (a*6^k-1-x)=R.s (a-1-q)+R.s (6^k-1-u) := by
    rw [show a*6^k-1-x=(a-1-q)*6^k+(6^k-1-u) by omega]
    exact R.prefixSum _ k _ (by change _<6^k;omega)
  have : R.s (6^k-1-u)+R.s u=5*k := R.complement k u rem
  rw [lo,hi]
  unfold q at *;omega

theorem belowDigit {k d x : Nat} (hd : 1≤d ∧ d≤5) (lt : x<d*6^k) :
    R.s (d*6^k-1-x)+R.s x=5*k+(d-1) := by
  have q : x/6^k<d := (Nat.div_lt_iff_lt_mul (R.pow_pos k)).mpr lt
  have lower := Nat.zero_le (x/6^k)
  rw [reflectDigits lt,R.small (d-1-x/6^k) (by change _<6;omega),
    R.small (x/6^k) (by change _<6;omega)]
  omega

theorem wordDigit {k d a i : Nat}
    (cases : (d=1 ∧ a=2) ∨ (d=5 ∧ (a=6 ∨ a=11))) (lt : i<d*6^k) :
    R.s (a*6^k-1-i)+R.s i=5*k+d := by
  have q : i/6^k<d := (Nat.div_lt_iff_lt_mul (R.pow_pos k)).mpr lt
  have hi : i<a*6^k := Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (by omega))
  have lower := Nat.zero_le (i/6^k)
  rw [reflectDigits hi,R.small (i/6^k) (by change _<6;omega)]
  have e : R.s (a-1-i/6^k)=R.s ((a-1-i/6^k)/6)+(a-1-i/6^k)%6 := R.s_div _
  rw [e,R.small ((a-1-i/6^k)/6) (by change _<6;omega)]
  omega

private theorem parity {t x : Nat} (small : x<5) (eq : (2^t*x)%5=1) :
    x=side 1 t ∨ x+side 1 t=5 := by
  induction t generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt small] at eq
    exact .inl eq
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,← Nat.mul_mod_mod] at eq
    have h := ih (Nat.mod_lt _ (by decide : 0<5)) eq
    unfold side at h ⊢
    split at h <;> split <;> omega

theorem wordPhase {k d a i v t c b : Nat} {y : Int} (hk : 2≤k)
    (clk : t+i=a*6^k) (val : y+(v:Int)+1=(d*6^k:Nat))
    (co : (b+a)%5=(d+c)%5) (g : phase 0 t y=1) : Tagged 1 c b i v := by
  have product (u : Nat) : (u*6^k)%5=u%5 := by
    rw [Nat.mul_mod,power k,Nat.mul_one,Nat.mod_mod]
  have := product a
  have := product d
  have label : ((y-(t:Int)+(0:Nat)+2)%5).toNat=Six.phase c b i v := by
    unfold Six.phase;omega
  rw [phase,label] at g
  have div : 2 ∣ a*6^k := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (by decide : 2 ∣ 6^2) (Nat.pow_dvd_pow 6 hk)) a
  have same : side 1 i=side 1 t := by unfold side;split <;> split <;> omega
  refine ⟨.inl rfl,?_⟩
  rw [same]
  exact parity (Nat.mod_lt _ (by decide)) g

end Classification.Six.Signed

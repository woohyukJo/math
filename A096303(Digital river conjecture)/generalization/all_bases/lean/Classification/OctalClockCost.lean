import Classification.OctalMass
namespace Classification.Octal.Cost

/-- Integer weight of the clock prefix [0,n). -/
def clock (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => clock k n+price k (O.s n)

variable {k x y j n a : Nat} {f : Nat → Nat}

theorem clockMono (k : Nat) (le : x≤y) : clock k x≤clock k y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    rw [clock];have := ih (by omega);omega

theorem clockPart (hj : j<8) (hn : n≤8^k) :
    clock (k+1) (j*8^k+n)=clock (k+1) (j*8^k)+R j*clock k n := by
  induction n with
  | zero => simp only [clock,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,clock,ih (by omega),atPrefix hj hn,
      clock,Nat.mul_add,Nat.add_assoc]

theorem whole (k : Nat) : clock k (8^k)=T*S^k := by
  induction k with
  | zero =>
    change clock 0 1=_
    rw [clock,clock,O.s_zero,priceTop,Nat.pow_zero,Nat.pow_zero,Nat.zero_add]
  | succ k ih =>
    have g (j : Nat) (hj : j<8) :
        clock (k+1) ((j+1)*8^k)=clock (k+1) (j*8^k)+R j*(T*S^k) := by
      rw [Nat.succ_mul,clockPart hj (Nat.le_refl _),ih]
    rw [Nat.pow_succ',g 7 (by decide),g 6 (by decide),g 5 (by decide),
      g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),g 0 (by decide),
      Nat.zero_mul,clock,Nat.zero_add]
    simp only [← Nat.add_mul]
    change S*(T*S^k)=T*S^(k+1)
    rw [Nat.pow_succ',Nat.mul_left_comm]

theorem zeros (n k : Nat) : clock (n+k) (8^k)=D^n*(T*S^k) := by
  induction n with
  | zero => rw [Nat.zero_add,Nat.pow_zero,Nat.one_mul,whole]
  | succ n ih =>
    have g := clockPart (k:=n+k) (n:=8^k) (by decide : 0<8)
      (Nat.pow_le_pow_right (by decide : 0<8) (by omega : k≤n+k))
    rw [Nat.zero_mul,Nat.zero_add,clock,Nat.zero_add,show R 0=D by decide] at g
    rw [Nat.add_right_comm n 1 k,g,ih,Nat.pow_succ',Nat.mul_assoc]

theorem shortClock (hk : 10≤k) :
    clock k (4097*8^(k-5))=D*(T*S^(k-1))+R 1*(D^4*(T*S^(k-5))) := by
  have eq : 4097*8^(k-5)=1*8^(k-1)+8^(k-5) := by
    rw [show k-1=4+(k-5) by omega,Nat.pow_add,Nat.one_mul]
    omega
  have g := clockPart (k:=k-1) (n:=8^(k-5)) (by decide : 1<8)
    (O.pow_mono (by omega : k-5≤k-1))
  rw [show k-1+1=k by omega] at g
  have u := zeros 1 (k-1)
  rw [show 1+(k-1)=k by omega,Nat.pow_one] at u
  have w := zeros 4 (k-5)
  rw [show 4+(k-5)=k-1 by omega] at w
  rw [eq,g,Nat.one_mul,u,w]

theorem initialCost (v : Valid a k f) (hx : x<8^k) :
    f x≤2*clock k x := by
  induction x with
  | zero => rw [v.zero];omega
  | succ x ih =>
    have g : f (x+1)≤f x+2*price k (O.s x) := v.increment hx
    have b := ih (by omega)
    rw [clock];omega

theorem compare (ha : a=1 ∨ a=2) (hk : 10≤k) :
    22^a*(2*clock k (8^(k-7))) + 25^a*clock k (4097*8^(k-5)) <
      22^a*(target a*D*S^(k-1)) := by
  have base : 22^a*(2*(D^7*(T*1))) +
      25^a*(D*(T*S^6)+R 1*(D^4*(T*S^2))) < 22^a*(target a*D*S^6) := by
    rcases ha with rfl|rfl <;> decide +kernel
  have pos : 0<S := by decide +kernel
  have g := Nat.mul_lt_mul_of_pos_right base (Nat.pow_pos pos (n:=k-7))
  have f := zeros 7 (k-7)
  rw [show 7+(k-7)=k by omega] at f
  rw [shortClock hk,f,show k-1=6+(k-7) by omega,show k-5=2+(k-7) by omega,
    Nat.pow_add S 6,Nat.pow_add S 2]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at g ⊢
  exact g

end Classification.Octal.Cost

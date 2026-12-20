import PowerFamily.Cap
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def floorSum (m : Int) : Nat → Int
  | 0 => 0
  | n+1 => floorSum m n + (m+n)/D

theorem incSum (m : Int) (n : Nat) :
    R.floorSum (m+1) n + m/D = R.floorSum m n + (m+n)/D := by
  induction n with
  | zero => simp [floorSum]
  | succ n ih =>
    rw [floorSum,floorSum,show m+1+n=m+(n+1:Nat) by omega]
    omega

theorem floorPeriod (m : Int) : R.floorSum m D=m := by
  have p : (0:Int)<D := by have := R.low;omega
  have step (x : Int) : R.floorSum (x+1) D = R.floorSum x D+1 := by
    have t := R.incSum x D
    have d := Int.add_mul_ediv_left x 1 (by omega : (D:Int) ≠ 0)
    rw [Int.mul_one] at d
    omega
  have base : R.floorSum 0 D=0 := by
    have aux (n : Nat) (h : n≤D) : R.floorSum 0 n=0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [floorSum,ih (by omega),Int.zero_add,Int.zero_add]
        exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    exact aux _ (by omega)
  cases m with
  | ofNat m =>
    induction m with
    | zero => exact base
    | succ m ih =>
      change R.floorSum ((m+1:Nat):Int) D = ((m+1:Nat):Int)
      change R.floorSum m D = m at ih
      rw [Int.natCast_succ,step]
      omega
  | negSucc n =>
    induction n with
    | zero =>
      change R.floorSum (-1) D = -1
      have t := step (-1)
      rw [show (-1:Int)+1=0 by decide] at t
      omega
    | succ n ih =>
      have t := step (Int.negSucc (n+1))
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega] at t
      omega

theorem gainRow (y : Nat → Int) (t : Nat) (m : Int)
    (h : ∀ j<b, y (t+j+1)+(D:Int)-1 ≤ y (t+j)+D*((m+j)/D)) :
    y (t+b)+((D:Int)-1)*b ≤ y t+D*(m+(m+D)/D) := by
  have aux (n : Nat) (hn : n≤b) :
      y (t+n)+((D:Int)-1)*n ≤ y t+D*R.floorSum m n := by
    induction n with
    | zero => simp [floorSum]
    | succ n ih =>
      have a := ih (by omega)
      have bnd := h n hn
      rw [floorSum,Int.natCast_succ,Int.mul_add,Int.mul_add,Int.mul_one,← Nat.add_assoc]
      omega
  have e := aux b (by omega)
  have s : R.floorSum m b = m+(m+D)/D := by
    rw [R.base,floorSum,R.floorPeriod]
  rwa [s] at e

theorem gainRows (y : Nat → Int) (t : Nat) (m : Int)
    (h : ∀ i<R.M, y (t+i+1)+(D:Int)-1 ≤ y (t+i)+D*((m+R.s i)/D)) :
    2*y (t+R.M)+2*((D:Int)-1)*b*b ≤ 2*y t +
      D*(2*b*m+(D:Int)*b+2*(m+D+((m+D+D)/D))) := by
  have l := R.base
  have row (j : Nat) (hj : j<b) :
      y (t+j*b+b)+((D:Int)-1)*b ≤ y (t+j*b)+D*((m+j)+(m+D+j)/D) := by
    rw [show m+D+j=m+j+D by omega]
    apply R.gainRow
    intro i hi
    have u := Nat.mul_le_mul_right b hj
    rw [Nat.succ_mul] at u
    have a := h (j*b+i) (by unfold M;rw [Nat.pow_two];omega)
    rw [Nat.mul_comm j b,R.digit j i hi,R.small j hj,Nat.mul_comm b j,← Nat.add_assoc,
      Int.natCast_add,← Int.add_assoc m] at a
    exact a
  have aux (n : Nat) (hn : n≤b) :
      2*y (t+n*b)+2*((D:Int)-1)*b*n ≤
      2*y t+D*(2*n*m+((n:Int)-1)*n+2*R.floorSum (m+D) n) := by
    induction n with
    | zero => simp [floorSum]
    | succ n ih =>
      have a := ih (by omega)
      have w := row n hn
      rw [Nat.succ_mul n b,← Nat.add_assoc t,floorSum,Int.natCast_succ]
      clear row ih h
      generalize R.D=d at *
      generalize R.b=q at *
      arith
  have e := aux b (by omega)
  have eq : R.floorSum (m+D) b=m+D+(m+D+D)/D := by
    conv => lhs;arg 3;rw [l]
    rw [floorSum,R.floorPeriod]
  rw [eq,show (b:Int)-1=D by omega,show b*b=R.M from (Nat.pow_two b).symm] at e
  exact e

end PowerFamily.Radix

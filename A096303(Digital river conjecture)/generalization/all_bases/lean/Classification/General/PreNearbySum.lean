import Init

/-! Integer sums for finite carry experiments. All averages in the
argument are written after multiplication by the sample count. -/
namespace Classification.General.PreNearby

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n

namespace total
variable {m n b : Nat} {f g : Nat → Int}

theorem congr (h : ∀ i < n, f i=g i) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i l => h i (by omega)),h n (Nat.lt_succ_self _)]

theorem mono (h : ∀ i < n, f i ≤ g i) : total f n ≤ total g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Int.add_le_add (ih (fun i l => h i (by omega))) (h n (Nat.lt_succ_self _))

theorem const (v : Int) (n : Nat) : total (fun _ => v) n = n*v := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem add (f g : Nat → Int) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total]; omega

theorem sub (f g : Nat → Int) (n : Nat) :
    total (fun i => f i-g i) n=total f n-total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total]; omega

theorem mul (v : Int) (f : Nat → Int) (n : Nat) :
    total (fun i => v*f i) n=v*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Int.mul_add]

theorem partition (f : Nat → Int) (m n : Nat) :
    total f (m+n)=total f m+total (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [← Nat.add_assoc,total,ih,total,Int.add_assoc]

theorem blocks (f : Nat → Int) (m b : Nat) :
    total f (m*b)=total (fun i => total (fun j => f (i*b+j)) b) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [Nat.succ_mul,partition,ih,total]

theorem exchange (f : Nat → Nat → Int) (m n : Nat) :
    total (fun i => total (f i) n) m=total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => simp [total,const]
  | succ m ih =>
    rw [total,ih,← add]
    apply congr
    intro j _
    rw [total]

theorem cyclic (f : Nat → Int) (le : m ≤ n) :
    total (fun i => f ((i+m)%n)) n=total f n := by
  have split := partition (fun i => f ((i+m)%n)) (n-m) m
  rw [Nat.sub_add_cancel le] at split
  have first : total (fun i => f ((i+m)%n)) (n-m) = total (fun i => f (m+i)) (n-m) := by
    apply congr
    intro i l
    rw [Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  have second : total (fun i => f ((n-m+i+m)%n)) m=total f m := by
    apply congr
    intro i l
    rw [show n-m+i+m=n+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  rw [split,first,second,Int.add_comm,← partition,Nat.add_sub_of_le le]

theorem telescope (f : Nat → Int) (n : Nat) :
    total (fun i => f (i+1)-f i) n=f n-f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih]; omega

end total
end Classification.General.PreNearby

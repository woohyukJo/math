import Classification.General.PreNearbyCarry
import Classification.General.ExitDeficit

/-! One digit window of depth e. A carry through its top counts
as outright failure at price L. Here g is a positive multiple of
b-1 and the experiment uses the lower of the two positions. -/
namespace Classification.General.PreNearby

def inc (b g x : Nat) : Int :=
  (g:Int)+digits b (x+g)-digits b x

def trial (b L B g x : Nat) : Int :=
  if x+g < B then energy (inc b g x) else L

def cyclic (b B g x : Nat) : Int :=
  (g:Int)+((digits b ((x+g)%B):Int)-digits b x)

def error (b L B g x : Nat) := trial b L B g x - cyclic b B g x - 6

def Deep (b L e : Nat) := 3*L+1 < e ∧ L+(b-1)*e < b^(e-(3*L+1))

variable {b m L g x y r q n B : Nat}

theorem choose_depth (hb : 2 ≤ b) (L : Nat) : ∃ e, Deep b L e := by
  obtain ⟨n,high⟩ := affine_pow hb (b-1) ((b-1)*(3*L+1)+L)
  refine ⟨n+1+(3*L+1),by omega,?_⟩
  rw [Nat.add_sub_cancel,Nat.mul_add (b-1)]
  have := high (n+1) (by omega)
  omega

theorem width (hb : 2 ≤ b) (m : Nat) : (b-1)*m < b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := Nat.mul_le_mul_left (b-1) (Nat.pow_pos (n:=m) (by omega : 0 < b))
    rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at this
    rw [Nat.mul_succ,Nat.pow_succ']
    have := Nat.le_mul_of_pos_left (b^m) (by omega : 0 < b)
    omega

theorem closes (hb : 2 ≤ b) (dv : b-1 ∣ g) (x : Nat) :
    (↑(b-1 : Nat):Int) ∣ inc b g x := by
  have d := Int.ofNat_dvd.mpr dv
  have sub := Int.dvd_sub (ExitEval.digit_dvd hb (x+g)) (ExitEval.digit_dvd hb x)
  rw [show inc b g x=((digits b (x+g):Int)-↑(x+g:Nat))-((digits b x:Int)-x)+
    ((g:Int)+g) by unfold inc; omega]
  exact Int.dvd_add sub (Int.dvd_add d d)

theorem index (hb : 2 ≤ b) (size : g=(b-1)*m)
    (small : x < b^m) (low : y < b^m) (carry : x+g=b^m+y) :
    ∃ j ≤ 2*g+1, (b-1)*j+digits b x=g+digits b y+1 := by
  have dv : b-1 ∣ g := ⟨m,size⟩
  have bound := digits_power_bound hb small
  have upper := digits_power_bound hb low
  have val : digits b (b^m+y)=1+digits b y := by
    simpa only [Nat.one_mul,digits_small hb 1 hb] using digits_prefix hb 1 m y low
  have divides := closes hb dv x
  rw [inc,carry,val] at divides
  have eq : b-1 ∣ g+digits b y+1-digits b x := by
    apply Int.ofNat_dvd.mp
    rw [Int.ofNat_sub (by omega : digits b x ≤ g+digits b y+1),
      show (↑(g+digits b y+1:Nat):Int)-digits b x =
        (g:Int)+↑(1+digits b y:Nat)-digits b x by omega]
    exact divides
  obtain ⟨j,eq⟩ := eq
  have := Nat.le_mul_of_pos_left j (by omega : 0 < b-1)
  exact ⟨j,by omega,by omega⟩

theorem ordinary (small : x+g < B) (b L : Nat) :
    error b L B g x=penalty (inc b g x) := by
  rw [error,trial,if_pos small,cyclic,Nat.mod_eq_of_lt small,penalty,inc]
  congr 2
  omega

theorem boundary (hb : 2 ≤ b) (inside : x < b^n) (outside : b^n ≤ x+g) (L : Nat) :
    error b L (b^n) g x ≤ ↑(L+(b-1)*n : Nat) := by
  have := digits_power_bound hb inside
  rw [error,trial,if_neg (Nat.not_lt.mpr outside),cyclic]
  omega

theorem in_block (small : x < b^m) (high : q < b^n) : q*b^m+x < b^(n+m) := by
  have := Nat.mul_le_mul_right (b^m) high
  rw [Nat.succ_mul] at this
  rw [Nat.pow_add]
  omega

theorem regular_bound (hb : 2 ≤ b) (size : g=(b-1)*m) (fit : x+g < b^m)
    (high : q < b^n) (L : Nat) : error b L (b^(n+m)) g (q*b^m+x) ≤ 0 := by
  have small : q*b^m+x+g < b^(n+m) := by rw [Nat.add_assoc]; exact in_block fit high
  have limit := digits_power_bound hb (by omega : x < b^m)
  have stable : 0 ≤ inc b g (q*b^m+x) := by
    rw [inc,Nat.add_assoc,digits_prefix hb _ _ _ fit,digits_prefix hb _ _ _ (by omega)]
    omega
  rw [ordinary small,penalty,energy]
  split <;> omega

theorem borrow (hb : 2 ≤ b) (small : x < b^m) (low : y < b^m) (carry : x+g=b^m+y)
    (high : q < b^n-1) {j : Nat} (eq : (b-1)*j+digits b x=g+digits b y+1) (L : Nat) :
    error b L (b^(n+m)) g (q*b^m+x) = charge b j q := by
  have step : q*b^m+x+g=(q+1)*b^m+y := by rw [Nat.succ_mul,Nat.add_assoc,carry,Nat.add_assoc]
  have inside : q*b^m+x+g < b^(n+m) := step ▸ in_block low (by omega : q+1 < b^n)
  rw [ordinary inside,charge]
  congr 1
  rw [inc,step,digits_prefix hb _ _ _ low,digits_prefix hb _ _ _ small,raw]
  omega

end Classification.General.PreNearby

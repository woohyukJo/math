import Quaternary.Stride.Induction
import Quaternary.Travel
namespace Quaternary.Stride

def D (h : Nat) := L h-(3*h-1)
def K (h : Nat) := 3*h-2

theorem halfDigits {h B : Nat} (hh : 1≤h) (hb : B=L h) (q z : Nat) (hz : z<B) :
    s (q*B+z)=rho q+s z ∧ s (B-1-z)+s z=3*h-2 := by
  cases h with
  | zero => omega
  | succ k =>
    have eq := twice hh
    rw [Nat.pow_succ,← hb] at eq
    have e : q*B=2*q*4^k := by rw [show B=2*4^k by omega,Nat.mul_left_comm,← Nat.mul_assoc]
    have a : s (2*q+1)=rho q+1 := odd q
    rw [e]
    constructor
    · by_cases l : z<4^k
      · exact s_prefix _ _ _ l
      have t := s_prefix (2*q+1) k (z-4^k) (by omega)
      have r := s_prefix 1 k (z-4^k) (by omega)
      rw [Nat.succ_mul,show 2*q*4^k+4^k+(z-4^k)=2*q*4^k+z by omega,a] at t
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),small 1 (by decide)] at r
      omega
    by_cases l : z<4^k
    · have t := block 1 k z l
      rw [small 1 (by decide),show (1+1)*4^k=B by omega] at t
      omega
    have t := block 1 k (B-1-z) (by omega)
    rw [small 1 (by decide),show (1+1)*4^k=B by omega,show B-1-(B-1-z)=z by omega] at t
    omega

theorem gridSize {h : Nat} (hh : 250≤h) :
    16*h+10<L h ∧ 2*U (K h)<L h ∧ W (K h)<L h ∧ L h%3=2 ∧ D h%3=0 := by
  have t := twice (by omega : 1≤h)
  have := lin40 h (by omega)
  have := digitMod (4^h)
  have := powSum h
  unfold D K U W
  have a := powMono (a:=(3*h-2)/6+2) (b:=h) (by omega)
  rw [Nat.pow_add] at a
  have := powMono (a:=2*(3*h-2)/27) (b:=(3*h-2)/6) (by omega)
  omega

def Pos (B q x : Nat) (y : Int) := (x:Int)=(q*B:Nat)+y

theorem move {h q x B : Nat} {y : Int} (hh : 250≤h) (hb : B=L h)
    (hq : q<B) (p : Pos B q x y) (l : -(B:Int)≤y) (u : y<B) :
    Pos B (q+1) (T (D h) x) (update (K h) 1 (B-1-q) y) := by
  have sz := gridSize hh
  have e := comp (by omega : 1≤h) (i:=q) (by omega)
  rw [← hb] at e
  unfold Pos at *
  unfold T D update K
  rw [Nat.succ_mul q B,← hb]
  split
  · have b := (halfDigits (by omega : 1≤h) hb q y.toNat (by omega)).1
    rw [show q*B+y.toNat=x by omega] at b
    omega
  have qp : 1≤q := by by_cases t : q=0;rw [t,Nat.zero_mul] at p;omega;omega
  have e' := comp (by omega : 1≤h) (i:=q-1) (by omega)
  rw [← hb,show B-1-(q-1)=B-1-q+1 by omega] at e'
  have b := (halfDigits (by omega : 1≤h) hb (q-1) ((B:Int)+y).toNat (by omega)).1
  have c := (halfDigits (by omega : 1≤h) hb q (-1-y).toNat (by omega)).2
  rw [show B-1-(-1-y).toNat=((B:Int)+y).toNat by omega] at c
  rw [show (q-1)*B+((B:Int)+y).toNat=x by
      have : q*B=(q-1)*B+B := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel qp]
      omega] at b
  omega

theorem mirrorStep {h i B : Nat} {y : Int} (hh : 250≤h) (hb : B=L h)
    (hi : i+1<B) (l : y<0) :
    -1-update (K h) 1 (B-1-(i+1)) y=(F (-1-y).toNat:Int)+1-rho i := by
  have e := comp (by omega : 1≤h) (i:=i) (by omega)
  rw [← hb,show B-1-i=B-1-(i+1)+1 by omega] at e
  unfold update K F
  rw [if_neg (by omega)]
  omega

end Quaternary.Stride

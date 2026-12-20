import Nonary.Neutral
import Nonary.Rows
namespace Nonary

def row (h p q : Nat) (y : Int) :=
  ((((p*9^h+q)*9^h : Nat) : Int)+y).toNat

def mirror (h : Nat) (v : Int) := ((9^h : Nat) : Int)-1-v

theorem shiftRow (h p q : Nat) (y : Int) :
    row h p q ((9^h : Nat)+y) = row h p (q+1) y := by
  unfold row
  rw [← Nat.add_assoc,Nat.succ_mul]
  omega

theorem shiftBlock (h p : Nat) (y : Int) :
    row h p (9^h) y = row h (p+1) 0 y := by
  unfold row
  rw [Nat.succ_mul,Nat.add_zero]

theorem rowPositive {h p q : Nat} {b : Int} (hh : 800 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 9^h) {y : Int} (hl : 0 ≤ y) (hu : y < (9^h : Nat)) :
    T (drift h) (row h p q y) =
      row h p (q+1) ((F y.toNat : Int)+s q-8*h-b) := by
  have a := linear h (by omega)
  unfold T row F drift
  rw [show (((p*9^h+q)*9^h : Nat)+y).toNat=(p*9^h+q)*9^h+y.toNat by omega,
    s_prefix _ h _ (by omega),s_prefix _ h q hq,← Nat.add_assoc (p*9^h) q 1,Nat.succ_mul (p*9^h+q)]
  omega

theorem rowMirror {h p q : Nat} {b : Int} (hh : 800 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 9^h) {v : Int} (hl : 0 ≤ v) (hu : v < (9^h : Nat)) :
    T (drift h) (row h p q (mirror h v)) =
      row h p (q+1) (mirror h ((F v.toNat:Int)+b-s q)) := by
  rw [rowPositive hh hp hq (by unfold mirror; omega) (by unfold mirror; omega)]
  have c := s_compl h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((9^h:Nat):Int)-1-v).toNat=9^h-1-v.toNat by omega]
  omega

theorem negRow {h p q : Nat} {b : Int} (hh : 800 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 9^h) {y : Int} (hl : -(9^h : Nat) ≤ y) (hu : y < 0) :
    T (drift h) (row h p (q+1) y) =
      row h p (q+1+1) (-1-((F (-1-y).toNat:Int)+b-s q)) := by
  rw [← shiftRow,← shiftRow h p (q+1)]
  rw [show ((9^h:Nat):Int)+y=mirror h (-1-y) by unfold mirror; omega,
    rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror
  congr 1
  omega

theorem neutralPrefix : (s 8 : Int) + (-6) = 2 := by rw [small 8 (by decide)]; decide
theorem activePrefix : (s 9 : Int) + 1 = 2 := by
  have a : s 9 = 1 := powSum 1
  omega

end Nonary

import Quaternary.Neutral
import Quaternary.Rows
namespace Quaternary

def row (h p q : Nat) (y : Int) :=
  ((((p*4^h+q)*4^h : Nat) : Int)+y).toNat

def mirror (h : Nat) (v : Int) := ((4^h : Nat) : Int)-1-v

theorem shiftRow (h p q : Nat) (y : Int) :
    row h p q ((4^h : Nat)+y) = row h p (q+1) y := by
  unfold row
  rw [← Nat.add_assoc,Nat.succ_mul]
  omega

theorem shiftBlock (h p : Nat) (y : Int) :
    row h p (4^h) y = row h (p+1) 0 y := by
  unfold row
  rw [Nat.succ_mul,Nat.add_zero]

theorem rowPositive {h p q : Nat} {b : Int} (hh : 750 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 4^h) {y : Int} (hl : 0 ≤ y) (hu : y < (4^h : Nat)) :
    T (drift h) (row h p q y) =
      row h p (q+1) ((F y.toNat : Int)+s q-3*h-b) := by
  have a := linear h (by omega)
  unfold T row F drift
  rw [show (((p*4^h+q)*4^h : Nat)+y).toNat=(p*4^h+q)*4^h+y.toNat by omega,
    s_prefix _ h _ (by omega),s_prefix _ h q hq,← Nat.add_assoc (p*4^h) q 1,Nat.succ_mul (p*4^h+q)]
  omega

theorem rowMirror {h p q : Nat} {b : Int} (hh : 750 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 4^h) {v : Int} (hl : 0 ≤ v) (hu : v < (4^h : Nat)) :
    T (drift h) (row h p q (mirror h v)) =
      row h p (q+1) (mirror h ((F v.toNat:Int)+b-s q)) := by
  rw [rowPositive hh hp hq (by unfold mirror; omega) (by unfold mirror; omega)]
  have c := s_compl h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((4^h:Nat):Int)-1-v).toNat=4^h-1-v.toNat by omega]
  omega

theorem negRow {h p q : Nat} {b : Int} (hh : 750 ≤ h) (hp : (s p : Int)+b = 2)
    (hq : q < 4^h) {y : Int} (hl : -(4^h : Nat) ≤ y) (hu : y < 0) :
    T (drift h) (row h p (q+1) y) =
      row h p (q+1+1) (-1-((F (-1-y).toNat:Int)+b-s q)) := by
  rw [← shiftRow,← shiftRow h p (q+1)]
  rw [show ((4^h:Nat):Int)+y=mirror h (-1-y) by unfold mirror; omega,
    rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror
  congr 1
  omega

theorem neutralPrefix : (s 3 : Int) + (-1) = 2 := by rw [small 3 (by decide)]; decide
theorem activePrefix : (s 4 : Int) + 1 = 2 := by
  have a : s 4 = 1 := powSum 1
  omega

end Quaternary

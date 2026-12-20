import Quaternary.Stride.Seven
import Quaternary.Grid
namespace Quaternary.Ordinary

theorem rowPositive {h p q d b : Nat} (hh : 750 ≤ h) (hp : d+s p=4^h-3*h+b)
    (hq : q < 4^h) {y : Int} (hl : 0 ≤ y) (hu : y < (4^h : Nat)) :
    T d (row h p q y) =
      row h p (q+1) ((F y.toNat : Int)+s q-3*h+b) := by
  have a := linear h (by omega)
  unfold T row F
  rw [show (((p*4^h+q)*4^h : Nat)+y).toNat=(p*4^h+q)*4^h+y.toNat by omega,
    s_prefix _ h _ (by omega),s_prefix _ h q hq,← Nat.add_assoc (p*4^h) q 1,Nat.succ_mul (p*4^h+q)]
  omega

theorem rowMirror {h p q d b : Nat} (hh : 750 ≤ h) (hp : d+s p=4^h-3*h+b)
    (hq : q < 4^h) {v : Int} (hl : 0 ≤ v) (hu : v < (4^h : Nat)) :
    T d (row h p q (mirror h v)) =
      row h p (q+1) (mirror h ((F v.toNat:Int)-b-s q)) := by
  rw [rowPositive hh hp hq (by unfold mirror; omega) (by unfold mirror; omega)]
  have c := s_compl h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((4^h:Nat):Int)-1-v).toNat=4^h-1-v.toNat by omega]
  omega

theorem negRow {h p q d b : Nat} (hh : 750 ≤ h) (hp : d+s p=4^h-3*h+b)
    (hq : q < 4^h) {y : Int} (hl : -(4^h : Nat) ≤ y) (hu : y < 0) :
    T d (row h p (q+1) y) =
      row h p (q+1+1) (-1-((F (-1-y).toNat:Int)-b-s q)) := by
  rw [← shiftRow,← shiftRow h p (q+1)]
  rw [show ((4^h:Nat):Int)+y=mirror h (-1-y) by unfold mirror; omega,
    rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror
  congr 1
  omega

end Quaternary.Ordinary

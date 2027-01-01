import Classification.General.RadixInnerLight
import Classification.General.RadixInnerTail
import Classification.General.PreFourth

/-! A single pair of rational weights certifies the global inner-window test for every b≥257, without a radix scan. -/
namespace Classification.General.Radix
namespace Inner

open Mass
variable {b n m j k t u q v x y d l a : Nat} {z : Weight}

def firstCut (b : Nat) := 3*b/40
def secondCut (b : Nat) := b-2*firstCut b

theorem tests (hb : 257≤b) :
    PreInner.Tests b (firstCut b) (secondCut b) (PreInner.price b)
      (PreObserve.z b) (heavy (den b)) := by
  have counts : 14*firstCut b≥b := by
    unfold firstCut
    by_cases l : b≤266
    · have : 19≤3*b/40 := by omega
      omega
    omega
  have size : 0<firstCut b ∧ 2*firstCut b<b := by unfold firstCut;omega
  have split : b=secondCut b+(firstCut b+firstCut b) := by unfold secondCut;omega
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · apply light_test (by omega) size.1 (by omega) split _ (by omega)
    unfold PreInner.price;omega
  apply tail (by unfold den;omega : 2≤den b) size.1 _ split
  · unfold secondCut firstCut den PreInner.price;omega
  unfold firstCut den;omega

theorem coarse (hb : 257≤b) (rates : PreInner.Rates b) {A : Int} (le : A≤PreInner.price b) :
    PreInner.Coarse b A := by
  have base : 128≤b := by omega
  have left := light_cal base
  have right := heavy_cal hb
  exact ((tests hb).weaken left.1 right.1 le).coarse (by omega)
    (rates.support base left) (rates.support base right)

theorem signed (hb : 257≤b) (rates : PreInner.Rates b) (bound : 2*t≤b+3) :
    PreInner.Coarse b (↑(t+1:Nat):Int) :=
  coarse hb rates (by unfold PreInner.price;omega)

theorem local_exit (hb : 257≤b) (rates : PreInner.Rates b)
    (fac : b-1=2^a*m) (odd : m%2=1) (cut : PreInner.denominator b≤k) :
    ∃ T W, LocalExitLaw b m T W k (PreInner.price b) :=
  (PreInner.choose (by omega : 128≤b)).1.local_exit fac odd cut
    (coarse hb rates (Int.le_refl _))
end Inner

end Classification.General.Radix

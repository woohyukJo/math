import Classification.Decimal.Grid.Words
import Classification.Decimal.Front.Five
import Classification.Decimal.Front.Result

namespace Classification.Decimal.GateBound
open Clock Envelope

theorem smallCore {k : Nat} (hk : 88≤k) : SmallFive (8+k) := by
  intro i j x y time low tag path
  have entry : x≤Grid.space k 61+Grid.pad k 5 := by
    rw [show 8+k-4=k+4 by omega] at low
    exact Nat.le_trans low (Nat.le_add_right _ _)
  have cut : j≤Grid.time k 20001 := by
    have a : 10^(8+k-1)=10^7*10^k := by rw [← Nat.pow_add,show 8+k-1=7+k by omega]
    have b : Grid.time k 20001=20001000*10^k := by
      rw [Grid.time,show k+3=3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    rw [a,Nat.add_sub_cancel_left] at time
    rw [b];omega
  have g := (Grid.limitFive hk entry tag).2 path cut
  have : Grid.pad k 5<10^(k+4) := D.powStrict (by omega : k-(4*5+1)<k+4)
  have a : 10^(8+k-1)=1000*10^(k+4) := by
    change _=10^3*10^(k+4)
    rw [← Nat.pow_add,show 8+k-1=3+(k+4) by omega]
  unfold Grid.space at g
  rw [a];omega

theorem smallFive {h : Nat} (hh : 96≤h) : SmallFive h := by
  have g := smallCore (by omega : 88≤h-8)
  rw [Nat.add_sub_of_le (by omega : 8≤h)] at g
  exact g

/-- One small state anywhere from Q up to, but excluding, 3Q suffices. -/
def Dip (h u : Nat) := ∃ i r w, Run D h 5 u i r w ∧ 10^(h-1)≤i ∧
  i<3*10^(h-1) ∧ w≤((10^(h-1)+61*10^(h-4):Nat):Int)

theorem dipOfRepeat {h u i : Nat} (s : Scene h 3 u)
    (lo : 10^(h-1)≤i) (hi : i<3*10^(h-1)) (r : RepeatAt h 5 u i) : Dip h u := by
  have hh := s.height
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  obtain ⟨m,x,hx,p⟩ := reset s r (by omega)
  exact ⟨i,m+1,x,p,lo,hi,by omega⟩

theorem quietOfDip {h u : Nat} (hh : 96≤h) (s : Scene h 3 u) (dip : Dip h u) :
    Quiet h 3 3 u := by
  obtain ⟨i,r,w,path,lo,hi,cap⟩ := dip
  exact afterSmall s (smallFive hh) path lo hi cap

end Classification.Decimal.GateBound

namespace Classification.Decimal
open GateBound

def FifthDip := ∃ L, ∀ h≥L, ∀ u, Scene h 3 u → Dip h u

theorem windowOfDip (law : FifthDip) : FifthWindow := by
  obtain ⟨L,f⟩ := law
  exact ⟨L+96,fun h hh u s => quietOfDip (by omega) s (f h (by omega) u s)⟩

theorem fromDip (law : FifthDip) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e := fromFifth (windowOfDip law) other

end Classification.Decimal

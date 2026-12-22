import Classification.OctalTimingBounds
import Classification.OctalTimingFast
import Classification.OctalTimingPortion
import Classification.OctalLagPeak

namespace Classification.Octal.Timing
open Clock GateBound Ascend Envelope

variable {m h u c i x j y k : Nat}

/-- Any early arrival at the moving target would force fast progress. -/
def Avoid (T i x : Nat) := ∀ C, 64 ∣ C → C≤T →
    ∀ j y, j≤T → j≤C+2 → Path 4 i x j y → y<8*C

def Lag (m : Nat) := ∀ i x y, x≤7*m+19 → Tagged 2 4 0 i x →
    Path 4 i x (8^m) y → Avoid (8^m) i x → y≤7*8^m

theorem cutPath (p : Path c i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ z, Path c i x k z ∧ Path c k z j y := by
  induction p with
  | refl =>
    have e := Nat.le_antisymm lo hi
    subst k
    exact ⟨_,.refl _ _,.refl _ _⟩
  | @step t v b a z e rest ih =>
    by_cases done : t=k
    · subst k;exact ⟨_,.refl _ _,.step e rest⟩
    obtain ⟨w,p,q⟩ := ih (by omega) hi
    exact ⟨w,.step e p,q⟩

theorem noCheckpoint (hm : 70≤m) (tag : Tagged 2 4 0 i x)
    (path : Path 4 i x (7*8^m) y) (low : y<48*8^m) :
    Avoid (8^m) i x := by
  intro C dvd bound t z _ time p
  by_cases early : z<8*C
  · exact early
  have big : 64≤8^m := O.pow_mono (by omega : 2≤m)
  have q := suffix p path (by omega)
  have b := fastEnd hm dvd (by omega) time (by omega : 8*C≤z)
    ((fromPath p).tagged tag) q
  omega

theorem excludeMiddle (hm : 78≤m) (lag : Lag m) (entry : x≤7*m+19 ∨ i≤2)
    (tag : Tagged 2 4 0 i x) (path : Path 4 i x (7*8^m) y)
    (low : y<48*8^m) : y<28*8^m := by
  have avoid := noCheckpoint (by omega) tag path low
  have small : x≤7*m+19 := by
    rcases entry with l|t
    · exact l
    have : 64≤8^m := O.pow_mono (by omega : 2≤m)
    have := avoid 0 (Nat.dvd_zero _) (by omega) i x (by omega) t (.refl _ _)
    omega
  have last {t z : Nat} (lo : 8^m≤t) (b : z≤7*8^m)
      (ph : Tagged 2 4 0 t z) (q : Path 4 t z (7*8^m) y) : y<28*8^m := by
    obtain ⟨lab,r⟩ := shiftOne (c:=3) lo (by omega : 7*8^m≤8*8^m) ph (fromPath q)
    exact Grid.lagPeak (by omega) (by omega) b lab r
  by_cases late : 8^m≤i
  · have : 16*m+16<8^m := O.linearGrowth m (by omega)
    exact last late (by omega) tag path
  obtain ⟨z,p,q⟩ := cutPath path (by omega : i≤8^m) (by omega)
  exact last (Nat.le_refl _) (lag i x z small tag p avoid) ((fromPath p).tagged tag) q

theorem split (hh : 80≤h) (s : Scene h 2 3 u) (sp : Sparse h)
    (lag : Lag (h-2)) : SplitAtTwo h u := by
  intro r w p
  by_cases g : Gap h w
  · obtain ⟨k,lo,hi,rep⟩ := force hh s sp p g
    have eq : 8^(h-1)=8*8^(h-2) := by
      rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
    have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    have : 0<8^(h-1) := O.pow_pos _
    obtain ⟨n,_,z,q⟩ := visit O s.setup (show 8^(h-1)<O.b^h by change _<8^h;omega)
    obtain ⟨b,t⟩ := bounds hh s lo hi rep q
    obtain ⟨j,v,_,e,tag,path⟩ := restart hh s q (by omega)
    have := excludeMiddle (by omega) lag (by omega : v≤7*(h-2)+19 ∨ j≤2) tag path (by omega)
    omega
  unfold Gap at g
  omega

def LagLaw := ∃ M, ∀ m≥M, Lag m

theorem gapLaw (law : LagLaw) : GapLaw := by
  obtain ⟨M,g⟩ := law
  obtain ⟨T,b⟩ := GateBound.eventually
  obtain ⟨S,sp⟩ := sparsity
  refine ⟨M+T+S+O.b^O.B+80,?_⟩
  intro s level u input
  have := scaleSize s
  have ctx : Scene s.h 2 3 u :=
    ⟨.inr rfl,by decide,by omega,⟨by omega,by decide,input.1⟩,input,b _ (by omega)⟩
  exact split (by omega) ctx (sp _ (by omega)) (g _ (by omega))

theorem fromLag (law : LagLaw) (three : SideThree) (e : Nat) : ExactCycles 8 7 e :=
  fromGap (gapLaw law) three e

end Classification.Octal.Timing

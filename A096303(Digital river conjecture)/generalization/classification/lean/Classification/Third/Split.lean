import Classification.Third.Retain
import Classification.Third.Last

namespace Classification.Octal.Third
open GateBound Clock Envelope Ascend

/-- Trace a nonnegative suffix back to the chosen boundary. If it
    started later, its first value came from a repeat or a sign change. -/
theorem fromBoundary {h u r i j : Nat} {w : Int} (s : Scene h 1 3 u)
    (p : Run O h 4 u j r w) (lo : i≤j) (pos : 0≤w) :
    ∃ k x, i≤k ∧ (x≤7*h+4 ∨ k=i) ∧ Tagged 1 4 0 k x ∧ Path 4 k x j w.toNat := by
  induction p with
  | init =>
    exact ⟨0,_,lo,.inr (by omega),runTag s .init pos,.refl _ _⟩
  | @advance t n z prev ok lt ih =>
    have next : Run O h 4 u (t+1) n (trial O h 4 t z) := .advance prev ok lt
    by_cases edge : t+1=i
    · exact ⟨t+1,_,lo,.inr edge,runTag s next pos,.refl _ _⟩
    by_cases good : 0≤z
    · obtain ⟨k,x,l,b,g,q⟩ := ih (by omega) good
      refine ⟨k,x,l,b,g,q.trans (.step ?_ (.refl _ _))⟩
      rw [trial,if_pos good] at pos ⊢
      omega
    refine ⟨t+1,_,lo,.inl ?_,runTag s next pos,.refl _ _⟩
    rw [trial,if_neg good,show O.D=7 from rfl];omega
  | @repeatRow t n z prev ok big _ =>
    have next : Run O h 4 u t (n+1) (trial O h 4 t z-(8^h:Nat)) := .repeatRow prev ok big
    have b := (repeatSmall O (fits O s.setup) ok big).2.2.1
    change trial O h 4 t z-((8^h:Nat):Int)<((7*h+4:Nat):Int) at b
    exact ⟨t,_,lo,.inl (by omega),runTag s next pos,.refl _ _⟩

theorem split : ∃ L, ∀ h≥L, ∀ u, Scene h 1 3 u → SplitAtQ h u := by
  obtain ⟨M,ret⟩ := retain
  refine ⟨M+80,?_⟩
  intro h hh u s r w p
  have : 0<8^(h-17) := O.pow_pos _
  by_cases neg : w<0
  · exact .inl (by omega)
  have pow : 8^(h-1)=8*8^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  obtain ⟨i,x,lo,small,tag,path⟩ :=
    fromBoundary s p (by omega : 7*8^(h-2)≤8^(h-1)) (by omega)
  by_cases high : ((8^(h-2):Nat):Int)≤w+14*(h:Int)
  · exact .inr high
  have avoid (t v : Nat) (time : t≤8^(h-1)) (g : Path 4 i x t v) : v<8^(h-2) := by
    by_cases low : v<8^(h-2)
    · exact low
    have q := Timing.suffix g path time
    rw [show h-1=h-2+1 by omega] at q
    have := ret (h-2) (by omega) t v _ (by omega) q
    omega
  have last := lastWord (i:=i) (x:=x) (y:=w.toNat) (by omega : 64≤h-4)
    (by rw [show h-4+2=h-2 by omega];exact lo)
    (by rw [show h-4+2=h-2 by omega];intro;omega) tag
    (by rw [show h-4+3=h-1 by omega];exact path)
    (by rw [show h-4+3=h-1 by omega,show h-4+2=h-2 by omega];exact avoid)
  rw [show h-4+1=h-3 by omega,show h-4-13=h-17 by omega] at last
  exact .inl (by omega)

def DelayLaw := ∃ L, ∀ h≥L, ThirdDelay h

theorem ofDelay (law : DelayLaw) : SideThree := by
  obtain ⟨L,g⟩ := law
  obtain ⟨M,f⟩ := split
  obtain ⟨T,b⟩ := GateBound.eventually
  refine ⟨L+M+T+O.b^O.B+80,?_⟩
  intro s level
  have := scaleSize s
  refine ⟨g _ (by omega),?_⟩
  intro u input
  have ctx : Scene s.h 1 3 u :=
    ⟨.inl rfl,by decide,by omega,⟨by omega,by decide,input.1⟩,input,b _ (by omega)⟩
  exact f _ (by omega) u ctx

theorem classification (law : DelayLaw) (e : Nat) : ExactCycles 8 7 e :=
  fromThird (ofDelay law) e

end Classification.Octal.Third

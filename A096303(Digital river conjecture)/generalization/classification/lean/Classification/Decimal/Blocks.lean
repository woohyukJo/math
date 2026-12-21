import Classification.Decimal.Merge
import Classification.Decimal.Placement
import Classification.Reduction

namespace Classification.Decimal

def Entry (s : Scale) (j u : Nat) :=
  Clock.Admits D 9 decLabel 1 s.h (2+j) u

def Transfer (s : Scale) (j u v : Nat) :=
  (∃ n, Clock.Passes D s.h (2+(j+1)) u n v) ∧ Entry s j v

/-- For all sufficiently large scales, three successive transfers put the
    unit class in the last block on a path to one of the six marks. -/
def ToMarks :=
  ∃ L, ∀ s : Scale, L≤s.l → ∀ u v w z,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Marks s z

theorem carry {s : Scale} {j u : Nat} (big : D.b^D.B≤s.h)
    (hj : j<3) (input : Entry s (j+1) u) :
    ∃ v, Transfer s j u v ∧
      Gate.Cross D (s.h+s.h) (Clock.drift D s.h (2+j+1)) u v := by
  have cap : 2+j+1≤2*D.D := by change 2+j+1≤2*9;omega
  obtain ⟨n,v,path,entry⟩ := Clock.next D (a:=2+j) table10 (by decide) (by decide)
    big cap input
  exact ⟨v,⟨⟨n,path⟩,entry⟩,path.2.2.2.1⟩

theorem blocksFromMarks (g : ToMarks) (e : Nat) :
    Gate.FourBlocks D e 2 9 decLabel 1 := by
  obtain ⟨L,run⟩ := g
  intro n
  let l := L+n+e+D.b^D.B+5
  obtain ⟨s,eq,bound,τ,place⟩ := scales e l (by unfold l;omega) (by unfold l;omega)
  have big : D.b^D.B≤s.h := by unfold l at *;omega
  refine ⟨s.h,s.d,τ,s.target,by unfold l at *;omega,place,?_⟩
  intro u small label db
  have a : Entry s 3 u := ⟨small,label,db⟩
  obtain ⟨v,b,hb⟩ := carry (j:=2) big (by decide) a
  obtain ⟨w,d,hd⟩ := carry (j:=1) big (by decide) b.2
  obtain ⟨z,f,hf⟩ := carry (j:=0) big (by decide) d.2
  have hit := run s (by unfold l at *;omega) u v w z a b d f
  rw [Gate.Chain]
  refine ⟨v,hb,?_⟩
  rw [Gate.Chain]
  refine ⟨w,hd,?_⟩
  rw [Gate.Chain]
  exact ⟨z,hf,merge s hit⟩

theorem units (g : ToMarks) (e : Nat) : OneLabel 10 e 9 decLabel 1 :=
  Gate.fromChains D table10 (by decide) (by decide) (blocksFromMarks g e)

theorem fromMarks (g : ToMarks) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e :=
  decimalFromBlocks (blocksFromMarks g e) other

end Classification.Decimal

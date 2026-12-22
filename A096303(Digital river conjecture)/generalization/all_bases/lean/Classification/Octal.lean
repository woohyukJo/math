import Classification.OctalPlacement
import Classification.Reduction

namespace Classification.Octal

/-- One of three positions in the last block, prior to the signed
    terminal calculation. -/
def Marks {p : Data} (s : Scale p) (u : Nat) :=
  if p.a=1 then Hit s u 39 5 ∨ Hit s u 44 7 ∨ Hit s u 47 3
  else Hit s u 378 5 ∨ Hit s u 405 12 ∨ Hit s u 416 2

def Entry {p : Data} (s : Scale p) (c j u : Nat) :=
  Clock.Admits O 7 octLabel c s.h (p.a+j) u

def Transfer {p : Data} (s : Scale p) (c j u v : Nat) :=
  (∃ n, Clock.Passes O s.h (p.a+(j+1)) u n v) ∧ Entry s c j v

/-- The remaining octal proof obligation. The bounds on l may depend
    on the label. There is no external drift or absolute prefix here. -/
def ToMarks (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → ∀ u v w z,
    Entry s c 3 u → Transfer s c 2 u v → Transfer s c 1 v w →
    Transfer s c 0 w z → Marks s z

variable {p : Data} {c j u v : Nat} {s : Scale p}

theorem carry (hp : p=first ∨ p=second) (big : O.b^O.B≤s.h)
    (hj : j<3) (input : Entry s c (j+1) u) :
    ∃ v, Transfer s c j u v ∧
      Gate.Cross O (s.h+s.h) (Clock.drift O s.h (p.a+j+1)) u v := by
  have cap : p.a+j+1≤2*O.D := by
    change p.a+j+1≤2*7
    rcases hp with rfl|rfl <;> simp [first,second] <;> omega
  obtain ⟨n,v,path,entry⟩ := Clock.next O (a:=p.a+j) table8 (by decide) (by decide)
    big cap input
  exact ⟨v,⟨⟨n,path⟩,entry⟩,path.2.2.2.1⟩

theorem blocksFromMarks (hp : p=first ∨ p=second) (g : ToMarks p c) (e : Nat) :
    Gate.FourBlocks O e p.a 7 octLabel c := by
  obtain ⟨L,run⟩ := g
  intro n
  let l := L+n+e+O.b^O.B+5
  obtain ⟨s,eq,_,bound,τ,place⟩ := scales p hp e l (by unfold l;omega) (by unfold l;omega)
  have big : O.b^O.B≤s.h := by unfold l at *;omega
  refine ⟨s.h,s.d,τ,s.target,by unfold l at *;omega,place,?_⟩
  intro u small label db
  have a : Entry s c 3 u := ⟨small,label,db⟩
  obtain ⟨v,b,hb⟩ := carry (j:=2) hp big (by decide) a
  obtain ⟨w,d,hd⟩ := carry (j:=1) hp big (by decide) b.2
  obtain ⟨z,f,hf⟩ := carry (j:=0) hp big (by decide) d.2
  have hit := run s (by unfold l at *;omega) u v w z a b d f
  rw [Gate.Chain]
  refine ⟨v,hb,?_⟩
  rw [Gate.Chain]
  refine ⟨w,hd,?_⟩
  rw [Gate.Chain]
  refine ⟨z,hf,?_⟩
  rcases hp with rfl|rfl
  · rw [Marks,if_pos (by decide)] at hit
    exact mergeFirst s z hit
  rw [Marks,if_neg (by decide)] at hit
  exact mergeSecond s z hit

theorem fromMarks (one : ToMarks second 1) (three : ToMarks first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  octalFromBlocks (blocksFromMarks (.inr rfl) one e) (blocksFromMarks (.inl rfl) three e)

end Classification.Octal

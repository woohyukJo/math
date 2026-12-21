import Classification.OctalGate
namespace Classification.Octal.GateBound

open Clock

def FirstTwo {p : Data} (s : Scale p) (c : Nat) :=
  ∀ u v w, Entry s c 3 u → Transfer s c 2 u v → Transfer s c 1 v w → InGate s.h w

def Tasks (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l →
    FirstTwo s c ∧ GateDelay p.a s.h ∧ Burst p.a s.h ∧ Relaunch p.a s.h

theorem entryLaw {p : Data} {c : Nat} (base : p=first ∧ c=3 ∨ p=second ∧ c=1)
    (tasks : Tasks p c) : EntryLaw p c := by
  obtain ⟨L,g⟩ := tasks
  obtain ⟨T,r⟩ := eventually
  refine ⟨L+T+O.b^O.B+64,?_⟩
  intro s hs u v w z input one two three
  have := scaleSize s
  have hh : 64≤s.h := by omega
  have ca : p.a=1 ∨ p.a=2 := by
    rcases base with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have lab : label p.a=c := by
    rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have pen : Admits O 7 octLabel (label p.a) s.h (p.a+1) w := by rw [lab];exact two.2
  have setup : Setup O s.h (p.a+1) w :=
    ⟨by omega,by change p.a+1≤2*7;omega,pen.1⟩
  have context : Scene s.h p.a 1 w := ⟨ca,by decide,hh,setup,pen,r _ (by omega)⟩
  obtain ⟨earlier,wait,burst,again⟩ := g s (by omega)
  obtain ⟨n,out⟩ := three.1
  have bound := transfer context wait burst again (earlier u v w input one two) out
  have grow : 8^(s.h/2)≤8^(s.h-8) := O.pow_mono (by omega : s.h/2≤s.h-8)
  unfold Near at *
  omega

theorem fromGate (one : Tasks second 1) (three : Tasks first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromEntries (entryLaw (.inr ⟨rfl,rfl⟩) one) (entryLaw (.inl ⟨rfl,rfl⟩) three) e

end Classification.Octal.GateBound

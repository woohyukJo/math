import Classification.OctalBurst
namespace Classification.Octal.GateBound

def AfterBurst (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → FirstTwo s c ∧ GateDelay p.a s.h ∧ Relaunch p.a s.h

theorem withBurst {p : Data} {c : Nat} (h : AfterBurst p c) : Tasks p c := by
  obtain ⟨L,g⟩ := h
  refine ⟨L+64,?_⟩
  intro s hL
  have := scaleSize s
  obtain ⟨first,delay,again⟩ := g s (by omega)
  exact ⟨first,delay,Speed.burst (by omega) _,again⟩

theorem fromThree (one : AfterBurst second 1) (three : AfterBurst first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromGate (withBurst one) (withBurst three) e

end Classification.Octal.GateBound

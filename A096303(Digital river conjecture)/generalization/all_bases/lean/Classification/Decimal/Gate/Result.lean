import Classification.Decimal.Gate.Restart

namespace Classification.Decimal
open GateBound

theorem scaleSize (s : Scale) : s.l<s.h := by
  have := s.wide
  have := s.room
  have := s.gap
  have := s.gap'
  have := s.fit
  have e : s.l<s.n := by
    by_cases lo : s.n≤s.l
    · have : 10^s.n≤10^s.l := D.pow_mono lo;omega
    omega
  omega

theorem context {s : Scale} {d u : Nat} (big : D.b^D.B≤s.h) (hh : 64≤s.h)
    (neg : Negative s.h) (hd : 1≤d ∧ d≤3) (entry : Entry s d u) :
    Scene s.h d u :=
  ⟨hd,hh,⟨big,by change 2+d≤2*9;omega,entry.1⟩,entry,neg⟩

theorem gatePass {h u n v : Nat} (s : Scene h 1 u)
    (arrive : InGate h u) (hit : Clock.Passes D h 3 u n v) :
    Near h (10^(h-4)) v := by
  have hh := s.height
  have g := transfer s (fun _ => Speed.burst hh) (Restart.relaunch hh) arrive hit
  have : 10^(h/2)≤10^(h-4) := D.pow_mono (by omega : h/2≤h-4)
  unfold Near at *;omega

theorem lastTwo : ∃ L, ∀ s : Scale, L≤s.l → ∀ u, Entry s 1 u → InGate s.h u →
    Gate.Chain D s.h 2 s.d 2 u s.target := by
  obtain ⟨T,neg⟩ := eventually
  refine ⟨T+D.b^D.B+64,?_⟩
  intro s level u input range
  have := scaleSize s
  have big : D.b^D.B≤s.h := by omega
  have ctx := context big (by omega) (neg _ (by omega)) (by decide : 1≤1 ∧ 1≤3) input
  obtain ⟨v,t,cross⟩ := carry (j:=0) big (by decide) input
  obtain ⟨n,p⟩ := t.1
  have marks := arrival (by omega) t.2 (gatePass ctx range p)
  rw [Gate.Chain]
  exact ⟨v,cross,merge s marks⟩

def FirstTwo := ∃ L, ∀ s : Scale, L≤s.l → ∀ u v w,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w → InGate s.h w

theorem entryLaw (law : FirstTwo) : EntryLaw := by
  obtain ⟨L,g⟩ := law
  obtain ⟨T,neg⟩ := eventually
  refine ⟨L+T+D.b^D.B+64,?_⟩
  intro s level u v w z input a b c
  have := scaleSize s
  have ctx := context (by omega) (by omega) (neg _ (by omega)) (by decide : 1≤1 ∧ 1≤3) b.2
  obtain ⟨n,p⟩ := c.1
  exact gatePass ctx (g s (by omega) u v w input a b) p

theorem fromTwo (law : FirstTwo) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e :=
  fromEntries (entryLaw law) other

end Classification.Decimal

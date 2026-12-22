import Classification.Decimal.Front.Reach
import Classification.Decimal.Front.Four
import Classification.Decimal.Front.Retain

namespace Classification.Decimal.GateBound
open Clock

def Quiet (h d k u : Nat) :=
  ∀ i, k*10^(h-1)≤i → i<late h d → ¬RepeatAt h (2+d) u i

def Band (h k v : Nat) := v≤k*10^(h-1)+81*h ∨ 10^h≤v+10^(h/2)

theorem quietResult : ∃ L, ∀ h≥L, ∀ {d k u n v : Nat}, Scene h d u →
    ((d=2 ∧ k=1) ∨ (d=3 ∧ k=3)) → Quiet h d k u →
    Passes D h (2+d) u n v → Band h k v := by
  obtain ⟨A,keep⟩ := retainHigh
  obtain ⟨B,recov⟩ := recoverTwo D
  refine ⟨A+B,?_⟩
  intro h hh d k u n v s casesK quiet hit
  by_cases some : ∃ i, late h d≤i ∧ i<10^h ∧ RepeatAt h (2+d) u i
  · obtain ⟨i,t,lt,r⟩ := some
    have g := lateRepeat s r t lt hit
    unfold Near at g
    unfold Band;omega
  have none (i : Nat) (lo : k*10^(h-1)≤i) (lt : i<10^h) : ¬RepeatAt h (2+d) u i := by
    by_cases early : i<late h d
    · exact quiet i lo early
    exact fun r => some ⟨i,by omega,lt,r⟩
  obtain ⟨i,r,x,lo,hi,top,p⟩ := reachHigh s casesK (recov h (by omega)) none
  exact .inl (keep h (by omega) s casesK hi top p (fun j t => none j (by omega)) hit)

def FourDelay (h : Nat) :=
  Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2)

def FourInput (h u : Nat) := u≤4*10^(h-1)+81*h ∨ 10^h≤u+10^(h/2)

theorem fromFiveBand {h v : Nat} (hh : 64≤h) (g : Band h 3 v) : FourInput h v := by
  have : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  unfold Band at g
  unfold FourInput;omega

theorem fourResult : ∃ L, ∀ h≥L, FourDelay h → ∀ {u n v : Nat}, Scene h 2 u →
    FourInput h u → Passes D h 4 u n v → InGate h v := by
  obtain ⟨L,go⟩ := quietResult
  refine ⟨L,?_⟩
  intro h hh wait u n v s input pass
  have q : Quiet h 2 1 u := by
    unfold Quiet
    rw [Nat.one_mul]
    exact quietFour s wait input
  have := go h hh s (.inl ⟨rfl,rfl⟩) q pass
  unfold Band at this
  rw [Nat.one_mul] at this
  exact this

end Classification.Decimal.GateBound

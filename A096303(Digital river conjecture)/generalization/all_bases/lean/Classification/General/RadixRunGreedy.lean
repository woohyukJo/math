import Classification.General.RadixRunRanges

/-! The smallest feasible charge is optimal for the next inequality. A scan accepts every real chain of failures, so a cut is a sound obstruction. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def scan (g : Nat) (w : Nat → Range) (i lower : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let v := w i
    let x := max lower v.lo
    decide (x≤v.hi) && scan g w ((i+1)%g) (x-1) n

def cut (c : Orbit b) (L g N : Nat) :=
  (List.range c.groups).all fun i => !(scan c.groups (ranges c L g) i 0 N)

def Lower (c : Orbit b) (L : Nat) (G : Nat → Nat) (g : Nat) :=
  ∀ i<c.groups, Test c L G i → g≤G i

namespace Chain
variable (a : Chain c L G)
include a

theorem survives (low : Lower c L G g) (seg : Segment c L G S N)
    (start : k≤G (S%c.groups)) :
    scan c.groups (ranges c L g) (S%c.groups) k N=true := by
  induction N generalizing S k with
  | zero => rfl
  | succ n ih =>
    have head : Test c L G (S%c.groups) := seg 0 (by omega)
    have fit := Nat.mod_lt S c.positive
    obtain ⟨l,h⟩ := a.fits head fit (low _ fit head)
    rw [scan,Bool.and_eq_true,decide_eq_true_eq,Nat.mod_add_mod]
    refine ⟨by omega,?_⟩
    by_cases ended : n=0
    · subst n;rfl
    have tail : Segment c L G (S+1) n := by
      intro t lt
      rw [show S+1+t=S+(t+1) by omega]
      exact seg _ (by omega)
    have next : Test c L G ((S+1)%c.groups) := tail 0 (by omega)
    have := a.slope _ head next
    exact ih tail (by omega)

theorem exclude (low : Lower c L G g) (done : cut c L g N=true) :
    ¬ Segment c L G S N := by
  intro seg
  have found := List.all_eq_true.mp done (S%c.groups)
    (List.mem_range.mpr (Nat.mod_lt _ c.positive))
  have survives := a.survives low seg (Nat.zero_le _)
  simp [survives] at found
end Chain
end Run

end Classification.General.Radix

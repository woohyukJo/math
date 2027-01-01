import Classification.General.RadixTransfer

/-! Two adjacent prices suffice to derive all zero-lead obstructions. Each extra analytic estimate is required only on the branch where it is used. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

def Hit (P : Mark → Prop) := ∃ w, P w ∧ w.miss=0

def MergeAt (c : Orbit b) (i f : Nat) :=
  ∃ H, ∀ k≥H, PreFast.Merges b (f+1) (c.Group (Price.next c i)) k

structure Second (c : Orbit b) (i f : Nat) : Prop where
  upper : PreInner.Coarse b (f+1)
  lower : ∃ H, ∀ n≥H, PreFourth.Lower b (f+1) (c.Group (Price.next c i)) n
  program : ∀ T W M Q, PreNext.Table c.asRow (Price.next c i) (f+1) T W M Q →
    MergeAt c i f → PreFast.Families b f (c.Group (Price.next c i))

structure LocalLine (c : Orbit b) (i f : Nat) (d : Int) (K : Nat) : Prop where
  low : d≤↑f
  span : 5*((f:Int)-d)≤3*(b:Int)
  peak : LinearPeak b d K (c.Group (Price.next c i))
  delay : PreTerminal.Delay b f (c.Group (Price.next c i))
  safe : SafeFrom b f (c.Group (Price.next c i))
  next : ¬FullLast c i f → ∀ U N P, Marks c i f d K U N P → Hit P → Second c i f

theorem LocalLine.leads (a : LocalLine c i f d K) (hb : 128≤b)
    (pos : 1≤f) (cap : f+1≤b) (line : Price.First c (Price.next c i) f)
    (fail : ¬Physical.Pre.Fast b f (c.Group (Price.next c i))) :
    FullLast c i f ∨ FullLast c i (f+1) := by
  by_cases available : FullLast c i f
  · exact .inl available
  obtain ⟨u,n,P,marks⟩ := (first_tables hb a.span a.low pos (by omega)
    a.peak line a.delay).resolve_left available
  have hit := marks.hit hb a.safe.protect fail
  have table := a.next available u n P marks hit
  obtain ⟨H,lower⟩ := table.lower
  rcases two_lists (c:=c) (i:=i) hb table.upper ⟨H,fun _ h => PreFourth.Lower.small (lower _ h)⟩ with
    all | ⟨T,W,M,Q,next⟩
  · exact .inr all
  have merge := table_merges hb a.span cap a.peak line next table.lower
  exact False.elim (fail (marks.fast hb hit a.safe (table.program T W M Q next merge)))

theorem LocalLine.suffix (a : LocalLine c i f d K) (hb : 128≤b)
    (pos : 1≤f) (cap : f+1≤b) (line : Price.First c (Price.next c i) f)
    (fail : ¬Physical.Pre.Fast b f (c.Group (Price.next c i))) :
    Failed c f i := by
  rcases a.leads hb pos cap line fail with hit|hit
  · exact ⟨f,by omega,by omega,hit⟩
  exact ⟨f+1,by omega,by omega,hit⟩

namespace Price

structure Estimates (c : Orbit b) (L g : Nat) : Prop where
  base : 257≤b
  floor : 6≤g
  top : Top c L
  lines : Lines c g
  localLine : ∀ i<c.groups, Miss c L g i → First c (next c i) (fee c L g i) →
    ∃ d K, LocalLine c i (fee c L g i) d K
  delay : ∀ i<c.groups, Miss c L g i →
    First c (next c i) (fee c L g i) → fee c L g i≤L →
    ∀ f, fee c L g i+2≤f → f≤L+2 → Physical.Pre.Fast b f (c.Group i)

theorem Estimates.facts (a : Estimates c L g) : Facts c L g := by
  refine ⟨a.base,a.floor,a.top,a.lines,?_,a.delay⟩
  intro i fit miss first
  obtain ⟨_,_,localLine⟩ := a.localLine i fit miss first
  have := a.base
  have := a.floor
  have := a.top.low.2
  have := (spec a.lines i L).1
  have := miss.cap a.base a.top
  exact localLine.suffix (by omega) (by omega) (by omega) first miss
end Price

end Classification.General.Radix

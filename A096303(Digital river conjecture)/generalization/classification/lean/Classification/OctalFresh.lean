import Classification.OctalLate
namespace Classification.Octal.GateBound

open Envelope Clock

def label (a : Nat) := if a=1 then 3 else 1

/-- The sign estimate is uniform over all inputs and all repeat counts. -/
def Negative (h : Nat) := ∀ c u i r w, Setup O h c u → i<8^h →
    Run O h c u i r w → 8*(-1-w)≤9*(7*(h:Int))

theorem eventually : ∃ T, ∀ h≥T, Negative h := by
  obtain ⟨T,g⟩ := Reverse.signed O 1
  refine ⟨T,?_⟩
  intro h ht c u i r w s hi p
  obtain ⟨E,lim,b⟩ := g h ht
  change 8*E≤7*h at lim
  have z : -1-w≤((7*h+E:Nat):Int) := b c u i r w (fits O s) s.init hi p
  omega

structure Scene (h a d u : Nat) : Prop where
  cycle : a=1 ∨ a=2
  stage : 1≤d ∧ d≤3
  height : 64≤h
  setup : Setup O h (a+d) u
  input : Admits O 7 octLabel (label a) h (a+d) u
  negative : Negative h

variable {h a d u i j r n v : Nat} {w : Int}

theorem runTag (s : Scene h a d u) (path : Run O h (a+d) u i r w)
    (nonneg : 0≤w) : Tagged a (a+d) 0 i w.toNat := by
  obtain ⟨m,e⟩ := Clock.phase O (fits O s.setup) path
  change w-i+(a+d:Nat)-1= -((2^(i+r)*(u+drift O h (a+d)):Nat):Int)+7*m at e
  have eq : Envelope.phase (a+d) 0 i w.toNat=(2^(i+r)*(u+drift O h (a+d)))%7 := by
    unfold Envelope.phase;omega
  unfold Tagged
  rw [eq,table8.power (by decide)]
  exact s.input.2.1

/-- The current nonnegative portion began small and after the cutoff. -/
def Fresh (h a d i : Nat) (w : Int) :=
  0≤w → ∃ k x, late h d≤k ∧ x≤7*h+5 ∧ Tagged a (a+d) 0 k x ∧
    Track (a+d) 0 k x i w.toNat

theorem freshStart (s : Scene h a d u) (path : Run O h (a+d) u i r w)
    (lo : late h d≤i) (low : w≤((7*h+5:Nat):Int)) : Fresh h a d i w := by
  intro nonneg
  exact ⟨i,w.toNat,lo,by omega,runTag s path nonneg,.start⟩

theorem freshCap (s : Scene h a d u) (hi : i<8^h)
    (small : Fresh h a d i w) (nonneg : 0≤w) : w.toNat+7*h+6≤8^(h/2) := by
  obtain ⟨_,_,lo,x,ph,p⟩ := small nonneg
  exact lateCap s.cycle s.stage s.height x lo (Nat.le_of_lt hi) ph p

theorem freshStep (s : Scene h a d u) (p : Run O h (a+d) u i r w)
    (lo : late h d≤i) (hi : i<8^h) (small : Fresh h a d i w) :
    trial O h (a+d) i w<((8^h:Nat):Int) ∧
    Run O h (a+d) u (i+1) r (trial O h (a+d) i w) ∧
    Fresh h a d (i+1) (trial O h (a+d) i w) := by
  have ok := (safe O s.setup.large (fits O s.setup) s.setup.init p hi).1
  have fit : 7*h+(a+d)≤8^h := fits O s.setup
  have coeff : a+d≤5 := by have := s.cycle;have := s.stage;omega
  by_cases nonneg : 0≤w
  · have cap := freshCap s hi small nonneg
    have g := (size h s.height).2.2.2.2
    have digits : O.s w.toNat≤7*h := O.lowDigits h _ (by change _<8^h;omega)
    let y := trial O h (a+d) i w
    have eq : y=w+O.s w.toNat+(a+d:Nat)-O.s i := by unfold y;rw [trial,if_pos nonneg]
    have top : y<((8^h:Nat):Int) := by omega
    refine ⟨top,.advance p ok top,?_⟩
    intro good
    change 0≤y at good
    obtain ⟨k,x,hk,l,t,path⟩ := small nonneg
    refine ⟨k,x,hk,l,t,.step path ?_ ?_⟩
    · change y.toNat+O.s i+0≤_;omega
    change Envelope.phase (a+d) 0 (i+1) y.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have eq : trial O h (a+d) i w=w+(7*h:Nat)+(a+d:Nat)-O.s (-1-w).toNat-O.s (i+1) := by
    rw [trial,if_neg nonneg];rfl
  have top : trial O h (a+d) i w<((8^h:Nat):Int) := by omega
  have next : Run O h (a+d) u (i+1) r (trial O h (a+d) i w) := .advance p ok top
  exact ⟨top,next,freshStart s next (by omega) (by omega)⟩

end Classification.Octal.GateBound

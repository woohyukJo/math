import Classification.Decimal.Gate.Late
namespace Classification.Decimal.GateBound

open Envelope Clock

/-- The sign estimate is uniform over all inputs and all repeat counts. -/
def Negative (h : Nat) := ∀ c u i r w, Setup D h c u → i<10^h →
    Run D h c u i r w → 8*(-1-w)≤9*(9*(h:Int))

theorem eventually : ∃ T, ∀ h≥T, Negative h := by
  obtain ⟨T,g⟩ := Reverse.signed D 1
  refine ⟨T,?_⟩
  intro h ht c u i r w s hi p
  obtain ⟨E,lim,b⟩ := g h ht
  change 10*E≤9*h at lim
  have z : -1-w≤((9*h+E:Nat):Int) := b c u i r w (fits D s) s.init hi p
  omega

structure Scene (h d u : Nat) : Prop where
  stage : 1≤d ∧ d≤3
  height : 64≤h
  setup : Setup D h (2+d) u
  input : Admits D 9 decLabel 1 h (2+d) u
  negative : Negative h

variable {h d u i j r n v : Nat} {w : Int}

theorem runTag (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (nonneg : 0≤w) : Tagged (2+d) 0 i w.toNat := by
  obtain ⟨m,e⟩ := Clock.phase D (fits D s.setup) path
  change w-i+(2+d:Nat)-1= -((2^(i+r)*(u+drift D h (2+d)):Nat):Int)+9*m at e
  have eq : Envelope.phase (2+d) 0 i w.toNat=(2^(i+r)*(u+drift D h (2+d)))%9 := by
    unfold Envelope.phase;omega
  have label : decLabel (Envelope.phase (2+d) 0 i w.toNat)=1 := by
    rw [eq,table10.power (by decide)]
    exact s.input.2.1
  have units : ∀ r : Fin 9, decLabel r.val=1 → r.val%3≠0 := by decide
  exact units ⟨Envelope.phase (2+d) 0 i w.toNat,Nat.mod_lt _ (by decide)⟩ label

/-- The current nonnegative portion began small and after the cutoff. -/
def Fresh (h d i : Nat) (w : Int) :=
  0≤w → ∃ k x, late h d≤k ∧ x≤9*h+5 ∧ Tagged (2+d) 0 k x ∧
    Track (2+d) 0 k x i w.toNat

theorem freshStart (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (lo : late h d≤i) (low : w≤((9*h+5:Nat):Int)) : Fresh h d i w := by
  intro nonneg
  exact ⟨i,w.toNat,lo,by omega,runTag s path nonneg,.start⟩

theorem freshCap (s : Scene h d u) (hi : i<10^h)
    (small : Fresh h d i w) (nonneg : 0≤w) : w.toNat+9*h+6≤10^(h/2) := by
  obtain ⟨_,_,lo,x,ph,p⟩ := small nonneg
  exact lateCap s.stage s.height x lo (Nat.le_of_lt hi) ph p

theorem freshStep (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤i) (hi : i<10^h) (small : Fresh h d i w) :
    trial D h (2+d) i w<((10^h:Nat):Int) ∧
    Run D h (2+d) u (i+1) r (trial D h (2+d) i w) ∧
    Fresh h d (i+1) (trial D h (2+d) i w) := by
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p hi).1
  have fit : 9*h+(2+d)≤10^h := fits D s.setup
  have coeff : 2+d≤5 := by have := s.stage;omega
  by_cases nonneg : 0≤w
  · have cap := freshCap s hi small nonneg
    have g := (size h s.height).2.2.2.2
    have digits : D.s w.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
    let y := trial D h (2+d) i w
    have eq : y=w+D.s w.toNat+(2+d:Nat)-D.s i := by unfold y;rw [trial,if_pos nonneg]
    have top : y<((10^h:Nat):Int) := by omega
    refine ⟨top,.advance p ok top,?_⟩
    intro good
    change 0≤y at good
    obtain ⟨k,x,hk,l,t,path⟩ := small nonneg
    refine ⟨k,x,hk,l,t,.step path ?_ ?_⟩
    · change y.toNat+D.s i+0≤_;omega
    change Envelope.phase (2+d) 0 (i+1) y.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have eq : trial D h (2+d) i w=w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    rw [trial,if_neg nonneg];rfl
  have top : trial D h (2+d) i w<((10^h:Nat):Int) := by omega
  have next : Run D h (2+d) u (i+1) r (trial D h (2+d) i w) := .advance p ok top
  exact ⟨top,next,freshStart s next (by omega) (by omega)⟩

end Classification.Decimal.GateBound

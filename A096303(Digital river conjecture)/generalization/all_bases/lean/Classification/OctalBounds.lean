import Classification.OctalEntry

namespace Classification.Octal

/-- An uninterrupted nonnegative comparison, ending at I=P-8192.
    This definition contains no physical orbit or prefix. -/
def Approach (h a i x : Nat) : Prop :=
  let I := 8^h-8192
  ∃ v : Nat → Nat, v i=x ∧
    (∀ j, i≤j → j<I → v j<8^h ∧ v (j+1)+O.s j=v j+O.s (v j)+a) ∧
    v I<I ∧ I≤v I+106

variable {p : Data} {s : Scale p} {c h a i x u M : Nat}

theorem along (fit : 7*h+a≤8^h) {I : Nat} (v : Nat → Nat) (start : i≤I)
    (step : ∀ j, i≤j → j<I → v j<8^h ∧ v (j+1)+O.s j=v j+O.s (v j)+a)
    (hit : O.Reaches (Clock.drift O h a) u (Clock.pos O h i (v i))) :
    O.Reaches (Clock.drift O h a) u (Clock.pos O h I (v I)) := by
  induction I with
  | zero => rw [show i=0 by omega] at hit;exact hit
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e] at hit;exact hit
    have last := ih (by omega) (fun k hk ht => step k hk (by omega))
    obtain ⟨le,eq⟩ := step j (by omega) (by omega)
    have ok : Clock.Valid O h (v j) := by
      change -((8^h:Nat):Int)≤_ ∧ _<((8^h:Nat):Int);omega
    apply O.reachTrans last
    refine ⟨1,?_⟩
    change O.T _ _=_
    rw [Clock.step O fit ok,Clock.trial,if_pos (by omega),Int.toNat_ofNat]
    congr 1;omega

theorem marksOfApproach (base : p=first ∧ c=3 ∨ p=second ∧ c=1)
    (entry : Entry s c 0 u) (hi : i≤2)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (Clock.pos O s.h i x))
    (g : Approach s.h p.a i x) : Marks s u := by
  obtain ⟨v,init,step,lo,lim⟩ := g
  let I := 8^s.h-8192
  have big := s.room
  have hI : i≤I := by unfold I;omega
  rw [← init] at hit
  have last := along s.fits v hI step hit
  let r := I-1-v I
  have hr : r<106 := by unfold r I;omega
  apply Window.fromDeficit base entry hr
  have e : v I+1+(8192+r)=8^s.h := by unfold r I;omega
  rw [show Clock.pos O s.h I (v I)=Window.deficit s.h r from
    Window.physical (8^s.h) I (v I) (8192+r) e] at last
  exact last

def OrdinaryBound (h a c M : Nat) :=
  ∀ i x, Early M i x → physicalLabel a i x=c → Approach h a i x

theorem fromNear (base : p=first ∧ c=3 ∨ p=second ∧ c=1) (hh : 40≤s.h)
    (wide : 2*(7*s.h)≤M) (fit : M<8^s.h)
    (bound : OrdinaryBound s.h p.a c M) (entry : Entry s c 0 u) (near : Near s.h M u) :
    Marks s u := by
  have ha : p.a≤2 := by rcases base with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  obtain ⟨i,x,g,hit⟩ := prepare hh ha wide fit entry.1 near
  have lab := preparedLabel entry (Nat.lt_of_le_of_lt g.2.2 fit) hit
  exact marksOfApproach base entry g.1 hit (bound i x g lab)

/-- Separate obligations. One concerns the first three crossings.
    The other concerns only the positive comparison on the final block. -/
def Earlier (s : Scale p) (c M : Nat) :=
  ∀ u v w z, Entry s c 3 u → Transfer s c 2 u v → Transfer s c 1 v w →
    Transfer s c 0 w z → Near s.h M z

def Bounds (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → ∃ M, 40≤s.h ∧ 2*(7*s.h)≤M ∧ M<8^s.h ∧
    Earlier s c M ∧ OrdinaryBound s.h p.a c M

theorem toMarks (base : p=first ∧ c=3 ∨ p=second ∧ c=1) (bounds : Bounds p c) :
    ToMarks p c := by
  obtain ⟨L,h⟩ := bounds
  refine ⟨L,?_⟩
  intro s hl u v w z i j k t
  obtain ⟨M,hh,wide,fit,early,late⟩ := h s hl
  exact fromNear base hh wide fit late t.2 (early u v w z i j k t)

theorem fromBounds (one : Bounds second 1) (three : Bounds first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromMarks (toMarks (.inr ⟨rfl,rfl⟩) one) (toMarks (.inl ⟨rfl,rfl⟩) three) e

end Classification.Octal

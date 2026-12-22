import Classification.Seven.Terminal.Meet

namespace Classification.Seven

/-- Incoming offsets for the four successive blocks. The second
    interval allows a signed overshoot on either side of 7^h. -/
def Domain (h a u : Nat) : Prop :=
  match a with
  | 4 => u≤7^h+6*h
  | 3 => u≤3*7^(h-1)+7*h ∨ (7^h≤u+7^(h-5) ∧ u≤7^h+7*h)
  | 2 => u≤7^(h-1)+48*h ∨ (7^h≤u+7^(h-5) ∧ u≤7^h+7*h)
  | _ => Terminal.Range h u

def Feeds (h a : Nat) : Prop :=
  ∀ u, Domain h a u → Aligned h a u → ∃ v, Across h a u v ∧ Domain h (a-1) v

theorem link {h a u d J : Nat} (hh : 10000≤h) (ha : a≤3)
    (feed : Feeds h (1+a)) (size : Domain h (1+a) u) (tag : Aligned h (1+a) u)
    (next : ∀ v, Domain h a v → Aligned h a v → Gate.Chain R h 1 d a v J) :
    Gate.Chain R h 1 d (a+1) u J := by
  obtain ⟨v,r,g⟩ := feed u size tag
  rw [Gate.Chain]
  refine ⟨v,r,next v ?_ ?_⟩
  · rwa [Nat.add_comm,Nat.add_sub_cancel] at g
  have : 300*h+600<7^h := Reverse.growth R _ (by omega)
  rw [Nat.add_comm 1 a] at r tag
  exact r.aligned (by omega) tag

def Transfers := ∃ L, ∀ h≥L, Feeds h 4 ∧ Feeds h 3 ∧ Feeds h 2

theorem blocks (g : Transfers) (e : Nat) : Blocks 7 e 1 3 unitLabel 1 := by
  obtain ⟨L,all⟩ := g
  intro n
  let l := n+e+L+10000
  have large : 10000≤l := by unfold l;omega
  have := Terminal.height large
  let h := Terminal.level l
  have hh : 10000≤h ∧ L≤h ∧ n≤h := by unfold h l at *;omega
  obtain ⟨f4,f3,f2⟩ := all h hh.2.1
  obtain ⟨t,p⟩ := Terminal.placement large (by unfold l;omega : e≤l)
  refine ⟨h,Terminal.post h,t,Terminal.left h,hh.2.2,p,?_⟩
  intro u bound one dbl
  have tag : Aligned h 4 u := Gate.sevenEntry dbl one
  apply link hh.1 (by decide : 3≤3) f4 bound tag
  intro v low gv
  apply link hh.1 (by decide : 2≤3) f3 low gv
  intro w small gw
  apply link hh.1 (by decide : 1≤3) f2 small gw
  intro x tiny gx
  exact Terminal.meet large tiny (Terminal.labelOfAligned hh.1 gx)

theorem cycles (g : Transfers) (e : Nat) : ExactCycles 7 3 e :=
  sevenFromBlocks (blocks g e)

theorem criterion (g : Transfers) {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 7 e x y ↔ (3 ∣ x+e ↔ 3 ∣ y+e) := by
  rw [cycles g e x y hx hy,table7.cycle (by decide)]
  unfold unitLabel
  split <;> split <;> omega

end Classification.Seven

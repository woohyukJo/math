import Classification.General.HoldTest

/-!
EntranceChain §4. A group carrying a verified comparison after a hold
cannot lead to a missed entrance if the following left interval is
wide enough. The late case needs only a comparison of exact ordinary
portions, with no assumption on the earlier holds of the block.
-/
namespace Classification.General.Physical

open FiniteEntrance Launch GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {e d0 h Y x k N j s i g t u t' u' q I M w l n K : Nat} {a d : Int}

/-- Heights at the end of an exact comparison, after deleting q
time cells. A linear loss is allowed on the small side, and a
fixed number l of cells plus the left tolerance on the large side. -/
def Terminal (b h n w l K y : Nat) : Prop :=
  y ≤ w*b^(h-1)+K*h ∨
    2*n*b^(h-1) ≤ 2*y+2*l*b^(h-1)+3*((b-1)*h)

def SplitAt (r : Obstruction.Row) (g : Nat) (a : Int) (h n w l K : Nat) : Prop :=
  ∀ {p : Int} {lo : Nat} {f : Nat → Nat}, 0 < lo → lo ≤ n*r.b^(h-1) →
    f lo ≤ r.b*h → ExactPortion r.b a lo (n*r.b^(h-1)) f →
    Matched.Group r g p → PortionPhase r.b a lo (n*r.b^(h-1)) f p →
    (∀ t, lo ≤ t → t ≤ n*r.b^(h-1) → f t < r.b^h) →
    Terminal r.b h n w l K (f (n*r.b^(h-1)))

def SplitEnds (r : Obstruction.Row) (g : Nat) (a : Int) (w l : Nat) : Prop :=
  ∃ K H, ∀ h ≥ H, ∀ n, 2 ≤ n → n < r.b → SplitAt r g a h n w l K

theorem SplitAt.transfer (split : SplitAt r g a h n w l K)
    (hb : 2 ≤ r.b) (hj : j < r.b) (hh : D.C.natAbs+r.b ≤ h)
    (cells : q+n = r.b) :
    EndLaw r g a h (resetHeight r D j h) (q*r.b^(h-1)) 0
      (Terminal r.b h n w l K) := by
  have full : q*r.b^(h-1)+n*r.b^(h-1) = r.b^h := by
    rw [← Nat.add_mul,cells,← Nat.pow_succ',show (h-1).succ=h by omega]
  have size := Int.natAbs_add_le D.C (j : Int)
  change (D.C+j).natAbs ≤ D.C.natAbs+j at size
  have whole := Nat.succ_mul (r.b-1) h
  rw [show (r.b-1).succ = r.b by omega] at whole
  have floor : resetHeight r D j h ≤ r.b*h := by unfold resetHeight; omega
  unfold EndLaw
  rw [show r.b^h-q*r.b^(h-1)=n*r.b^(h-1) by omega]
  intro p lo f pos hi start
  exact split pos hi (Nat.le_trans start floor)

theorem Terminal.sides {b y v : Nat} (ends : Terminal b h n w l K y)
    (hh : 1 ≤ h) (cells : q+n = b) (eq : b^h = v+1+y)
    (wide : q+l ≤ i) (right : w ≤ g) (cost : K ≤ N) :
    2*v ≤ 2*i*b^(h-1)+3*((b-1)*h) ∨ b^h ≤ v+1+(g*b^(h-1)+N*h) := by
  rcases ends with low|high
  · right
    have := Nat.mul_le_mul_right (b^(h-1)) right
    have := Nat.mul_le_mul_right h cost
    omega
  left
  have enough := Nat.mul_le_mul_right (b^(h-1)) wide
  rw [Nat.add_mul] at enough
  have full : q*b^(h-1)+n*b^(h-1) = b^h := by
    rw [← Nat.add_mul,cells,← Nat.pow_succ',show (h-1).succ=h by omega]
  rw [Nat.mul_assoc 2 i]
  rw [Nat.mul_assoc 2 n,Nat.mul_assoc 2 l] at high
  omega

/-- The q-cell deletion can be used on either side of the last hold.
If the hold is already present at qQ, the early comparison launches.
Otherwise only the final exact portion is passed to the split test. -/
theorem entry_after_hold (hr : r ∈ Obstruction.rows)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (hj : j+2 ≤ r.b)
    (large : D.C.natAbs+r.b ≤ h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (Z : FirstEntry r.b e h Y x j D.C t' u')
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) D.C)
    (room : smallWidth r.b h ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) s)
    (tag : GroupAt r e h Y x k D.C (j+1) s i)
    (group : g = Obstruction.nextGroup r.table i)
    (charge : D.C+↑(j+1 : Nat) = a+q)
    (pos : 1 ≤ q) (fit : q < r.b) (cells : q+n = r.b)
    (kit : Kit r.b (h-1) I M a (Matched.Group r g))
    (high : (Reverse.margin r.b : Int) ≤ a+↑(r.b-1 : Nat))
    (split : SplitAt r g a h n w l K) (cost : K ≤ N)
    (left : q+l ≤ F.left j g) (right : w ≤ launch r D j g (F.unit g)) :
    Entry F e h Y x k N j := by
  have hb := kit.base
  by_cases tiny : u' < smallWidth r.b h
  · exact Z.accepted (accept_small (by omega) Z (.inl tiny))
  have incoming : g = arrival r k t' := group.trans
    (tag.arrival_next hr (by omega) edge hj E tr room (by omega) last)
  rw [accept_iff Z,Data.leftSide,Data.rightSide]
  rw [← incoming]
  by_cases short : (stateAt r.b h D.C (j+1) u (s-(t+1))).clock ≤ q*r.b^(h-1)
  · rcases tag.free_tail E edge hb hj phase tr (width_lt (by omega) (by omega) fit)
        last short with small | ⟨X,run,init,step,exit⟩
    · exact (tiny small).elim
    rw [← group,charge] at run
    have stop := ordinary_end kit (by omega : 1 ≤ h) pos fit high X run init step u' exit
    have := Nat.mul_le_mul_right (r.b^(h-1))
      (Nat.mul_le_mul_left 2 (show q ≤ F.left j g by omega))
    exact .inl (by omega)
  have rule : EndLaw r g a h (resetHeight r D (j+1) h) (q*r.b^(h-1)) 0
      (Terminal r.b h n w l K) := split.transfer (by omega) hj large cells
  rw [group] at rule
  rcases arrival_of_end (q:=q) (a:=a) (lag:=0) (result:=Terminal r.b h n w l K)
      hr (by omega) edge hh hj phase E tr room last tag rule (by omega) with
      small | over | ⟨y,eq,out⟩
  · exact (tiny small).elim
  · right; omega
  exact out.sides (by omega) cells eq left right cost

end Classification.General.Physical

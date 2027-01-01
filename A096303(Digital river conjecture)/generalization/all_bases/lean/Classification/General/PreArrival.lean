import Classification.General.PreSigned

/-!
Location and release are separate statements. Location concerns the
part of the block up to the hold. Release concerns a signed comparison
at a fixed height, with no reference to the starting points or drift.
-/
namespace Classification.General.Physical.Pre
open GroupTiming Matched FiniteEntrance SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {e h Y x k d0 t u t' u' i j s g N T q : Nat}

def releaseWidth (D : Requests.Data) (j : Nat) := (D.C+j-D.floorMin).toNat+1

def Inside (r : Obstruction.Row) (D : Requests.Data) (h j q T : Nat) :=
  q*r.b^(h-1)+lag r.b h D.floorMin (D.C+j-q) < T ∧
    T+r.b^(h-2) < (q+1)*r.b^(h-1)

def Release (r : Obstruction.Row) (D : Requests.Data) (h : Nat) :=
  ∀ i < r.groups, Pass r D i → ∀ j q T, 3 ≤ j → j ≤ r.J → j ≤ q → q < r.b →
    Inside r D h j q T → unitAt r D (Obstruction.nextGroup r.table i) < D.C+j-q →
    ∀ X, Launch.Free r.b h (D.C+j) (Group r (Obstruction.nextGroup r.table i))
      X T (r.b^h) → 0 ≤ X T → X T ≤ (resetHeight r D j h : Int) →
      ↑(r.b^h : Nat) ≤ X (r.b^h)+1+↑(releaseWidth D j*r.b^(h-1) : Nat)

def Observed (r : Obstruction.Row) (D : Requests.Data) (e h Y x k : Nat) :=
  ∀ j s i t u, 3 ≤ j → j ≤ r.J → Pass r D i →
    LastMarked (BlockMark r.b e h Y x D.C) j s → GroupAt r e h Y x k D.C j s i →
    AfterCut r D e h Y x j s → OnTime r D e h Y x j s i →
    FirstEntry r.b e h Y x j D.C t u →
    let T := atHold r D h j t u s
    ∃ q, j ≤ q ∧ q < r.b ∧ Inside r D h j q T

theorem room_left (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (hj : 2 ≤ j) (top : j+1 ≤ r.J) : releaseWidth D (j+1) ≤ left r D j := by
  have hg := (Obstruction.row_groups hr).1
  have le := min_le_floor cov hg
  have cap := (unit_spec cov hg).1
  have up := (unit_spec cov hg).2.1
  have := cap_le cov hg
  have size := cov.shape.2.2.2.2.2.2.2.2
  unfold releaseWidth left maxLeft Reverse.margin
  rw [if_neg (by omega : j ≠ 1)]
  omega

theorem room_right (cov : Requests.Covered r D) (hg : g < r.groups) (j : Nat) :
    (unitAt r D g-localFloor D g).toNat ≤ launch r D j g (unitAt r D g) := by
  have := pre_le_floor (j:=j) cov hg
  unfold launch
  omega

theorem arrival (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 10 ≤ h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (Z : FirstEntry r.b e h Y x j D.C t' u')
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) D.C)
    (space : smallWidth r.b h ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) s)
    (tag : GroupAt r e h Y x k D.C (j+1) s i) (pass : Pass r D i)
    (hj : 2 ≤ j) (top : j+1 ≤ r.J) (beginning : j+1 ≤ q) (finish : q < r.b)
    (place : Inside r D h (j+1) q (atHold r D h (j+1) t u s))
    (thin : Thin r D (Obstruction.nextGroup r.table i) N h)
    (early : Release r D h) : Entry (fixed r D) e h Y x k N j := by
  have hb := (Obstruction.row_radix hr).1
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have bound := row_preceding hr
  have adj : j+2 ≤ r.b := by omega
  by_cases tiny : u' < smallWidth r.b h
  · exact Z.accepted (accept_small (by omega) Z (.inl tiny))
  have incoming := tag.arrival_next hr (by omega) edge adj E tr space (by omega) last
  rw [accept_iff Z,Data.leftSide,Data.rightSide]
  rw [← incoming]
  by_cases late : D.C+↑(j+1:Nat)-q ≤ unitAt r D (Obstruction.nextGroup r.table i)
  · right
    let g := Obstruction.nextGroup r.table i
    let target := fun v => v ≤ (unitAt r D g-localFloor D g).toNat*r.b^(h-1)+N*h
    have lateClock : q*r.b^(h-1)+lag r.b h D.floorMin (D.C+↑(j+1:Nat)-q) <
        (stateAt r.b h D.C (j+1) u (s-(t+1))).clock := place.1
    have outAt : u' < smallWidth r.b h ∨ r.b^h ≤ u'+1 ∨ ∃ y, r.b^h = u'+1+y ∧ target y := by
      refine SiteTiming.arrival_of_end (r:=r) (D:=D) (e:=e) (h:=h) (q:=q) (j:=j)
        (a:=D.C+↑(j+1:Nat)-q) (result:=target) (lag:=lag r.b h D.floorMin (D.C+↑(j+1:Nat)-q))
        hr rfl edge (by omega) adj phase E tr space last tag ?_ ?_
      · exact thin (j+1) q (D.C+↑(j+1:Nat)-q) adj finish late
      exact lateClock
    rcases outAt with small | over | ⟨y,eq,out⟩
    · exact (tiny small).elim
    · exact Nat.le_trans over (Nat.le_add_right _ _)
    have wide := Nat.mul_le_mul_right (r.b^(h-1)) (room_right cov hg j)
    dsimp only [target,g] at out
    exact Nat.le_trans (Nat.le_of_eq eq)
      (Nat.add_le_add_left (Nat.le_trans out (Nat.add_le_add_right wide _)) _)
  left
  obtain ⟨X,run,lo,up,final⟩ := signed hr edge adj phase E tr space last tag (by omega)
  have endBound := early i (tag.lt hr) pass (j+1) q _ (by omega) top beginning finish place
    (Int.lt_of_not_ge late) X run lo up
  rw [final] at endBound
  have le := Nat.mul_le_mul_right (r.b^(h-1)) (room_left hr cov hj top)
  change 2*u' ≤ 2*left r D j*r.b^(h-1) + _
  rw [Nat.mul_assoc]
  omega

end Classification.General.Physical.Pre

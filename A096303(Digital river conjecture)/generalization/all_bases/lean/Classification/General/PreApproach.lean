import Classification.General.PreSigned

/-!
Independent of the number of earlier holds, the last positive portion
is ordinary. Its first height is small unless it starts at clock zero.
The pre-hold phase is retained without shifting to the next group.
-/
namespace Classification.General.Physical.Pre

open FiniteEntrance Matched SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {e h Y x k d0 t u i j s T : Nat}

/-- The raw final update reaches the target. The physical update then
retains the clock, so the displayed output time is T+1. -/
def Approach (r : Obstruction.Row) (D : Requests.Data) (h j i T : Nat) : Prop :=
  ∃ lo τ w f p, PortionHit r.b (D.C+j) (r.b^h) lo (T+1) f τ w ∧
    Group r i p ∧ PortionPhase r.b (D.C+j) lo (T+1) f p ∧
    (lo=0 ∨ f lo ≤ r.b*h)

theorem approach (hr : r ∈ Obstruction.rows) (edge : BridgeBoundary r.b e d0 h Y D.C)
    (large : D.C.natAbs+r.b ≤ h) (phase : (2^k*r.x+(x+e))%(r.b-1)=0)
    (E : FirstEntry r.b e h Y x j D.C t u)
    (mark : BlockMark r.b e h Y x D.C j s) (tag : GroupAt r e h Y x k D.C j s i) :
    Approach r D h j i (atHold r D h j t u s) := by
  obtain ⟨hj,t0,u0,n,E0,tr,l,hl,rfl,hit⟩ := mark
  obtain ⟨rfl,rfl⟩ := E.unique E0
  have := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  obtain ⟨_,S,_⟩ := edge.chart hb hj
  have nonneg := (S.reset (tr.valid l hl).upper hit).1
  obtain ⟨v,tail⟩ := tr.positive_tail S hl nonneg
  have first := tail.first_hit tr hl hit
  have normal := E.normal_at edge hb hj phase v
  have same : countAt r.b h D.C j u l = countAt r.b h D.C j u v :=
    Chart.count_constant tail.le tail.plain
  have group := E.groupAt_iff.mp tag
  rw [preGroup,same] at group
  let exp := k+(t+1)+countAt r.b h D.C j u v
  have ok : Group r i ↑(2^exp*r.x : Nat) := ⟨exp,group.symm,rfl⟩
  rw [atHold,Nat.add_sub_cancel_left]
  refine ⟨_,_,_,_,_,first,ok,first.portion.phase (by omega) ?_,?_⟩
  · rw [tail.input (Nat.le_refl _) tail.le,
      Int.toNat_of_nonneg (tail.above v (Nat.le_refl _) tail.le)]
    exact normal
  rcases tail.start with start|height
  · subst v; exact .inl rfl
  right
  rw [tail.input (Nat.le_refl _) tail.le]
  have size := Int.natAbs_add_le D.C (j : Int)
  change (D.C+j).natAbs ≤ D.C.natAbs+j at size
  have full : (r.b-1)*h+h = r.b*h := by
    rw [← Nat.succ_mul,show (r.b-1).succ=r.b by omega]
  omega

end Classification.General.Physical.Pre

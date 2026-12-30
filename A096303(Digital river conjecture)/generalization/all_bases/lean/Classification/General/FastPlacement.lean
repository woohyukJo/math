import Classification.General.FastCell
import Classification.General.OuterTransfer

/-!
Assemble the inner and outer placements. A local comparison only has to
establish the positive-lead exit from the fast cell. The translation,
the nonzero phase test and the time cancellation are exact.
-/
namespace Classification.General

variable {b m e d c n X Y Z Q B r i x τ w T W N : Nat} {A C : Int}

/-- This is the single dynamical input from the inner fast cell.
No information about the outer clock or drift is assumed. -/
def FastExit (b m n Q c T W B : Nat) : Prop :=
  ∀ j y : Nat, 1 ≤ j → j ≤ 5*B → y ≤ 5*B → (j*b^n+y+c)%m ≠ 0 →
    CellExit b c Q (b^n) T W j y

structure FastPlacement (b m e d c n X Y Z Q B r i x T W N : Nat) (A C : Int) : Prop where
  base : 3 ≤ b
  odd : m%2 = 1
  divides : m ∣ b-1
  edge : BridgeBoundary b e d r Y C
  inner : FreeSquare b d n X (A + ↑(b-1 : Nat))
  cell : FastCell b d n (b^n) Q Z A c
  last : X = Z + Q*b^n
  all : AllLabels b d (b^n) X T W N m (A + ↑(b-1 : Nat))
  escape : FastExit b m n Q c T W B
  height : (b-1)*r = Z+i*b^n+x
  rows : 1 ≤ i ∧ i ≤ 3*B
  low : 3*B ≤ x
  high : x ≤ 4*B
  thin : 5*B < Q
  large : A.natAbs+C.natAbs+d ≤ n
  room : X+b^n ≤ b^r

def OuterBudget (b n B τ w : Nat) (C : Int) : Prop :=
  1 ≤ τ ∧ 1+C.natAbs+2*w+τ+(τ-1)*((2*(b-1)+1)*n) ≤ B

namespace FastPlacement

variable (p : FastPlacement b m e d c n X Y Z Q B r i x T W N A C)
include p

theorem base2 : 2 ≤ b := Nat.le_trans (by decide : 2 ≤ 3) p.base

theorem label_room : b^(r+r) ≤ Y := by
  obtain ⟨V,θ,hV,_,_,_,form,_⟩ := p.edge.form
  rw [form]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hV (Nat.pow_pos (by have := p.base; omega)))

theorem low_rule (u : Nat) (hu : u < b^r) :
    step b e (Y+u) = Y+step b d u := by
  obtain ⟨V,θ,_,_,hV,_,form,_⟩ := p.edge.form
  rw [form]
  have hle : b^r ≤ b^(r+r+θ) :=
    Nat.pow_le_pow_right (by have := p.base; omega) (by omega)
  exact right_block_step p.base2 hV (Nat.lt_of_lt_of_le hu hle)

/-- At the end of the outer transfer the nonzero test applies to the
local drift c. The same phase read one prefix higher uses drift d. -/
theorem arrive (budget : OuterBudget b n B τ w C)
    (nonzero : entryPhase m C τ w %m ≠ 0) :
    ∃ y, term b e (Y-τ*b^r-1-w) τ = Y+(Z+((i+τ-1)*b^n+y)) ∧
      CellExit b c Q (b^n) T W (i+τ-1) y ∧
      SameCycle m (entryPhase m C τ w) (Z+((i+τ-1)*b^n+y)+d) := by
  have hb := p.base2
  have odd := p.odd
  have thin := p.thin
  have room := p.room
  have last := p.last
  have rows := p.rows
  have small : Q ≤ b^n := by
    rw [p.cell.width]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have outer : LeftBlock b e (b^r) Y ((b-1)*r) C := by
    simpa using p.edge.chain 0 (by omega)
  obtain ⟨lead,cost⟩ := budget
  obtain ⟨y,_,width,hit⟩ := outer_transfer hb outer rfl small p.cell.digit_cost
    (by omega) p.height p.low p.high (by omega) lead (by omega) (by omega) p.large cost
  have ph := outer_transfer_phase hb p.divides (by omega) (p.edge.square hb p.label_room)
    (by omega : τ < b^r) (by omega : w < b^r)
    (p.edge.prefix_phase hb p.divides) (p.cell.phase hb p.divides) hit
  obtain ⟨align,nz⟩ := outer_transfer_label p.odd ph
  refine ⟨y,by simpa only [Nat.add_assoc] using hit,
    p.escape _ _ (by omega) (by omega) width (fun h => nonzero (nz.mp h)), ?_⟩
  refine align.trans (SameCycle.of_mod ?_)
  rw [show Z+((i+τ-1)*b^n+y)+d = (i+τ-1)*b^n+y+(Z+d) by omega,
    ← Nat.add_mod_mod _ (Z+d), p.cell.phase hb p.divides, Nat.add_mod_mod]

end FastPlacement

def FinalLanding (b e Y X Q T m N i s z : Nat) : Prop :=
  ∃ u k t : Nat, 1 ≤ u ∧ u ≤ T ∧ 1 ≤ k ∧ k ≤ m ∧
    t+i+u = Q+2+N+k ∧ term b e s t = Y+(X+z)

namespace FastPlacement

variable (p : FastPlacement b m e d c n X Y Z Q B r i x T W N A C)
include p

/-- The original lead τ cancels the change of input row in the inner
iteration count. This is FastPlacement (8). -/
theorem finish {s y z : Nat} (ht : 1 ≤ τ) (hz : z < b^n)
    (move : term b e s τ = Y+(Z+((i+τ-1)*b^n+y)))
    (inner : InnerLanding b d X Q T m N (i+τ-1) (Z+((i+τ-1)*b^n+y)) z) :
    FinalLanding b e Y X Q T m N i s z := by
  obtain ⟨u,k,t,hu,hu',hk,hk',time,eq⟩ := inner
  have room := p.room
  have small : term b d (Z+((i+τ-1)*b^n+y)) t < b^r := by omega
  exact ⟨u,k,τ+t,hu,hu',hk,hk',by omega,by rw [term_add,move,translate_term p.low_rule small,eq]⟩

theorem pair_timed {τ' w' : Nat} (budget : OuterBudget b n B τ w C)
    (budget' : OuterBudget b n B τ' w' C)
    (nz : entryPhase m C τ w %m ≠ 0) (nz' : entryPhase m C τ' w' %m ≠ 0)
    (same : SameCycle m (entryPhase m C τ w) (entryPhase m C τ' w')) :
    ∃ z < b^n,
      FinalLanding b e Y X Q T m N i (Y-τ*b^r-1-w) z ∧
      FinalLanding b e Y X Q T m N i (Y-τ'*b^r-1-w') z := by
  obtain ⟨_,move,ex,left⟩ := p.arrive budget nz
  obtain ⟨_,move',ex',right⟩ := p.arrive budget' nz'
  have both := (left.symm.trans same).trans right
  have hm := p.odd
  obtain ⟨z,hz,h,h'⟩ :=
    p.all.join_cell p.base2 p.divides (by omega) p.inner p.cell p.last ex ex' both
  exact ⟨z,hz,p.finish budget.1 hz move h,p.finish budget'.1 hz move' h'⟩

theorem hit_phase {s t : Nat} (budget : OuterBudget b n B τ w C)
    (hit : term b e s t = Y-τ*b^r-1-w) :
    SameCycle m (s+e) (entryPhase m C τ w) ∧
    ((s+e)%m ≠ 0 → entryPhase m C τ w %m ≠ 0) := by
  have room := p.room
  have odd := p.odd
  have sQ : Q ≤ b^n := by
    rw [p.cell.width]
    exact Nat.pow_le_pow_right (by have := p.base; omega) (by omega)
  have gap := p.thin
  obtain ⟨_,cost⟩ := budget
  have eq : (term b e s t+e)%m = entryPhase m C τ w %m := by
    rw [hit]
    exact p.edge.entry p.base2 p.divides (by omega) p.label_room (by omega) (by omega)
  refine ⟨(SameCycle.of_term p.base2 p.divides e s t).trans (SameCycle.of_mod eq), ?_⟩
  intro nz hz
  apply nz
  rw [← eq,← Nat.mod_mod_of_dvd _ p.divides, shifted p.base2,Nat.mod_mod_of_dvd _ p.divides] at hz
  have zero := odd_pow_two_cancel (t:=t) (x:=s+e) (y:=0) odd (by simpa using hz)
  simpa using zero

/-- Both starts may have arbitrary first passage times. Only the total
time after each passage is constrained by (8). -/
theorem meet_of_hits {s s' L U : Nat}
    (cost : 1+C.natAbs+2*U+L+(L-1)*((2*(b-1)+1)*n) ≤ B)
    (same : SameCycle m (s+e) (s'+e)) (nz : (s+e)%m ≠ 0) (nz' : (s'+e)%m ≠ 0)
    (left : EarlyHit b e (b^r) Y L U s) (right : EarlyHit b e (b^r) Y L U s') :
    Meet b e s s' := by
  obtain ⟨l,v,t,hl,hl',hv,h⟩ := left
  obtain ⟨l',v',t',hg,hg',hv',g⟩ := right
  have budget (a y : Nat) (lo : 1 ≤ a) (hi : a ≤ L) (cap : y ≤ U) : OuterBudget b n B a y C := by
    have := Nat.mul_le_mul_right ((2*(b-1)+1)*n) (Nat.sub_le_sub_right hi 1)
    exact ⟨lo,by omega⟩
  have b₁ := budget l v hl hl' hv
  have b₂ := budget l' v' hg hg' hv'
  obtain ⟨c₁,f⟩ := p.hit_phase b₁ h
  obtain ⟨c₂,f'⟩ := p.hit_phase b₂ g
  obtain ⟨_,_,⟨_,_,u,_,_,_,_,_,hit⟩,⟨_,_,u',_,_,_,_,_,hit'⟩⟩ :=
    p.pair_timed b₁ b₂ (f nz) (f' nz') ((c₁.symm.trans same).trans c₂)
  exact ⟨t+u,t'+u',by rw [term_add,h,hit,term_add b e s',g,hit']⟩

end FastPlacement

end Classification.General

import Classification.General.PreGraphWide

/-! The third simple cut of a seven-eighths launch either falls behind the delay threshold or projects onto the first-price permutation. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

open PreTerminal (Stage Record Stable gap gap_mono)

theorem Wide.third (w : Wide b h g L allow)
    (st : Stage b g A allow L U h) (stable : Stable b g allow L U h)
    (pos : 3≤n) (top : n≤b) (ord : lo≤n*b^h)
    (init : 8*x lo≤7*b^(h+1)) (path : ExactPortion b g lo (n*b^h) x)
    (ok : allow p) (phase : PortionPhase b g lo (n*b^h) x p)
    (under : ∀ t, lo≤t → t<n*b^h → x t<b^(h+2)) :
    10*x (n*b^h)≤(30+3*b)*b^(h+1) ∨
      ∃ t c, lo≤t ∧ t≤n*b^h ∧ Record b g allow L U h c ∧ Seen b h n x t c := by
  have hb := st.base
  have three := Nat.mul_le_mul_right (b^h) pos
  have stop : n*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ top
  have small := st.small
  have old := gap_mono b U (by omega : h≤h+2)
  have size := PreTerminal.entry_mono b L (by omega : h≤h+1)
  by_cases behind : x (max lo (3*b^h))+gap b U h<3*b^(h+1)
  · have fits : 10*(3*b^(h+1))+3*b*b^(h+1)<10*b^(h+2) := by
      rw [Nat.pow_succ' (n:=h+1),← Nat.mul_assoc 10,← Nat.add_mul,← Nat.mul_assoc 10]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have := st.deficit path ok phase ord three stop (by omega : n*b^h-3*b^h≤b^(h+1))
      fits behind
    left;rw [Nat.add_mul];omega
  have left : lo≤3*b^h := by
    apply Nat.le_of_not_gt; intro no
    rw [Nat.max_eq_left (by omega : 3*b^h≤lo)] at behind;omega
  rw [Nat.max_eq_right left] at behind
  obtain ⟨t,c,near,a⟩ := PreTerminal.first left (Nat.le_of_not_gt behind)
  have clock := a.clock
  have time := a.ord
  have value := a.value
  have limit : t≤n*b^h := by omega
  have cap (i : Nat) (l : lo≤i) (u : i≤n*b^h) (cut : i≤2*b^h) :=
    (w.cap path ok phase init under (by decide : 1≤2) (by omega) l u cut).2
      (Nat.le_refl _)
  have late : 2*b^h<t := by
    apply Nat.lt_of_not_ge;intro short
    have := cap t time limit short;omega
  have initial : x (max lo (2*b^h))≤2*b^(h+1)+PreTerminal.entry b L h := by
    by_cases before : lo≤2*b^h
    · rw [Nat.max_eq_right before];exact cap _ before (by omega) (Nat.le_refl _)
    rw [Nat.max_eq_left (by omega : 2*b^h≤lo)];omega
  have present := st.project_at (q:=2) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) limit) ok (phase.restrict (Nat.le_refl _) limit)
    (c:=c) (Nat.le_trans near (gap_mono b U (by omega : h≤h+1))) a late initial
  obtain ⟨s,y,l,r,seen,out⟩ := st.chain stable present (by decide : 2≤3) pos top
    (path.restrict time (Nat.le_refl _)) ⟨a.clock,a.value⟩ (Nat.le_refl _)
  exact .inr ⟨s,y,by omega,r,seen,out⟩

end Classification.General.PreFast.FastGraph

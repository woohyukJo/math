import Classification.OctalNoMiddle

namespace Classification.Octal.Fast
open Ascend

/-- The same reverse envelope works over a whole interval of orders.
    Its upper end chooses the floor, its lower end the recovery cost. -/
private def band (lo hi V : Nat) :=
  revCheck (7*hi) V 7 512 V &&
  decide (7*hi≤V) && decide (V<1024) && decide (V<8^lo) &&
  decide (cap V-(7*lo+7)<1024) &&
  decide (cap (cap V-(7*lo+7))+1<7*lo+7)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem bands :
    band 2 3 21=true ∧ band 4 6 43=true ∧ band 7 13 91=true ∧
    band 14 24 178=true ∧ band 25 47 333=true ∧ band 48 73 525=true := by
  decide +kernel

/-- A nonnegative first deficit z becomes negative on the second
    post-boundary step. The two clock digit costs are 0 and 1. -/
theorem small (m : Nat) (lo : 2≤m) (hi : m≤73) :
    ∃ V, V<8^m ∧ O.Rev (-7) (7*m) V false ∧
      ∀ r≤V, ∀ z : Nat, 0≤z → z+(7*m+7)≤r+O.s r → z+O.s z+1<7*m+7 := by
  have useBand (l u V : Nat) (hl : l≤m) (hu : m≤u) (g : band l u V=true) :
      ∃ W, W<8^m ∧ O.Rev (-7) (7*m) W false ∧
        ∀ r≤W, ∀ z : Nat, 0≤z → z+(7*m+7)≤r+O.s r → z+O.s z+1<7*m+7 := by
    simp only [band,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨⟨cert,floor⟩,size⟩,room⟩,next⟩,bound⟩ := g
    have rev : O.Rev (-7) (7*u) V false := cyclic size floor cert
    have grow : 8^l≤8^m := O.pow_mono hl
    refine ⟨V,Nat.lt_of_lt_of_le room grow,O.revMono rev (by omega) (by omega) (Nat.le_refl _),?_⟩
    intro r hr z _ step
    have := capBound hr size
    have := capBound (by omega : z≤cap V-(7*l+7)) next
    omega
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bands
  rcases (show m≤3 ∨ (4≤m ∧ m≤6) ∨ (7≤m ∧ m≤13) ∨ (14≤m ∧ m≤24) ∨
    (25≤m ∧ m≤47) ∨ 48≤m by omega) with h|h|h|h|h|h
  · exact useBand _ _ _ lo h b₁
  · exact useBand _ _ _ h.1 h.2 b₂
  · exact useBand _ _ _ h.1 h.2 b₃
  · exact useBand _ _ _ h.1 h.2 b₄
  · exact useBand _ _ _ h.1 h.2 b₅
  exact useBand _ _ _ h hi b₆

theorem inside {m z : Nat} (lo : 2≤m) (bound : z+O.s z+1<7*m+7) : z<8^m := by
  by_cases e : m=2
  · subst m;omega
  have : 16*m+16<8^m := O.linearGrowth m (by omega)
  omega

end Classification.Octal.Fast

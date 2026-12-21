import Classification.OctalAscent

namespace Classification.Octal.Ascend

/-- A ceiling for x+s(x) on the interval [0,v] for v<64.
    A completed lower octal row contributes at most 9*(v/8)+5. -/
def roof (v : Nat) := 9*(v/8)+max 5 (2*(v%8))

theorem roofBound {x v : Nat} (le : x≤v) (small : v<64) :
    x+O.s x≤roof v := by
  rw [digit (by omega : x<64)]
  unfold roof sum
  by_cases h : x/8=v/8 <;> omega

/-- Charge the clock digit at the falling input, before permitting
    a fresh deficit. The ordinary continuation pays the same cost. -/
def scan (K V : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | j+1,y =>
    decide (y≤V) && scan K V j (max (K-2) (roof y) - (1+dig j))

structure Ceiling (K N V : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i≤N, f i≤V
  fall : ∀ i<N, K≤f i+3+O.s i
  stay : ∀ i<N, ∀ r≤f (i+1), r+O.s r≤f i+1+O.s i

theorem scanSound {K N V y : Nat} (small : V<64) (len : N≤512)
    (g : scan K V N y=true) : ∃ f, Ceiling K N V f ∧ f N=y := by
  induction N generalizing y with
  | zero =>
    rw [scan] at g
    exact ⟨fun _ => y,⟨fun _ _ => of_decide_eq_true g,by intro;omega,by intro;omega⟩,rfl⟩
  | succ j ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨f,h,e⟩ := ih (by omega) g.2
    let F := fun i => if i≤j then f i else y
    refine ⟨F,⟨?_,?_,?_⟩,by unfold F;rw [if_neg (by omega)]⟩
    · intro i hi
      unfold F;split
      next a => exact h.bound i a
      exact g.1
    · intro i hi
      rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
      by_cases eq : i=j
      · subst i
        rw [digEq j (by omega)]
        omega
      exact h.fall i (by omega)
    intro i hi r hr
    rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i=j
    · subst i
      rw [show F (j+1)=y by unfold F;rw [if_neg (by omega)]] at hr
      have := roofBound hr (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]] at hr
    exact h.stay i (by omega) r hr

set_option maxRecDepth 4096 in
theorem smallOrders : (∃ f, Ceiling 14 64 18 f) ∧ (∃ f, Ceiling 21 512 49 f) := by
  obtain ⟨f,h,_⟩ := scanSound (by decide : 18<64) (by decide : 64≤512)
    (by decide +kernel : scan 14 18 64 0=true)
  obtain ⟨g,t,_⟩ := scanSound (by decide : 49<64) (by decide : 512≤512)
    (by decide +kernel : scan 21 49 512 0=true)
  exact ⟨⟨f,h⟩,⟨g,t⟩⟩

/-- If a deficit stays nonnegative, its upper bound must drop
    according to this list of strict post-boundary tests. -/
inductive Clears (K : Nat) : Nat → Nat → Nat → Prop
  | done {i v} (small : v<64) (drop : roof v+O.s i<K) : Clears K i v 1
  | step {i v w n} (small : v<64) (drop : roof v+O.s i≤K+w)
      (rest : Clears K (i+1) w n) : Clears K i v (n+1)

theorem clear14 : Clears 14 0 18 3 := by
  refine .step (w:=9) (by decide) ?_ (.step (w:=1) (by decide) ?_ (.done (by decide) ?_))
  all_goals rw [digit (by decide)] <;> decide

theorem clear21 : Clears 21 0 49 5 := by
  refine .step (w:=38) (by decide) ?_ (.step (w:=28) (by decide) ?_
    (.step (w:=16) (by decide) ?_ (.step (w:=5) (by decide) ?_ (.done (by decide) ?_))))
  all_goals rw [digit (by decide)] <;> decide

end Classification.Octal.Ascend

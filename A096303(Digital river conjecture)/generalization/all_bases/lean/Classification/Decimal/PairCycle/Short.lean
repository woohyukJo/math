import Classification.Decimal.PairCycle.Defs

namespace Classification.Decimal.PairCycle

/-- A bound before each row in decreasing order. A new deficit
    can be injected at any row. -/
structure Ceiling (c p m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, f i≤Cap m
  fall : ∀ i, 9*m≤f i+2+c+D.s i
  stay : ∀ i x, x≤f (i+1) → Deficit c p (i+1) x → x+D.s x≤f i+c+D.s i

namespace Short

def round (c p d i v : Nat) :=
  v-(v+1+8*(i+d+c)+(if i%2=0 then 9-p else p))%9

def next (c p H d i v : Nat) :=
  let z := round c p d i v
  max (H-2) (z+dig z)-(c+d+dig i)

def scan (c p H V d : Nat) : Nat → Nat → Bool
  | 0,v => decide (v≤V)
  | i+1,v => decide (v≤V) && scan c p H V d i (next c p H d i v)

def test (H V : Nat) := (List.range 9).all fun d =>
  scan 0 6 H V d 100 V && scan 1 3 H V d 100 V && scan 1 6 H V d 100 V

set_option maxHeartbeats 3000000 in
theorem checks : test 18 36=true ∧ test 27 90=true ∧ test 117 180=true := by
  decide +kernel

variable {c p H V d i j v x n : Nat}

theorem sound (ok : scan c p H V d n v=true) :
    ∃ f : Nat → Nat, f n=v ∧ (∀ i≤n, f i≤V) ∧
      ∀ i<n, f i=next c p H d i (f (i+1)) := by
  induction n generalizing v with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    exact ⟨fun _ => v,rfl,fun _ _ => ok,by intro;omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,last,bd,step⟩ := ih ok.2
    let g := fun i => if i≤n then f i else v
    refine ⟨g,by unfold g;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold g;split
      next a => exact bd _ a
      exact ok.1
    intro i hi
    rw [show g i=f i by unfold g;rw [if_pos (by omega)]]
    by_cases eq : i=n
    · subst i;rw [last,show g (n+1)=v by unfold g;rw [if_neg (by omega)]]
    rw [show g (i+1)=f (i+1) by unfold g;rw [if_pos (by omega)]]
    exact step _ (by omega)

theorem rounded (small : v<1000) (le : x≤v)
    (tag : Deficit c p (j+1) x) :
    let z := round c p (j/100%9) (j%100) v
    x+D.s x≤z+dig z := by
  intro z
  have g : x≤z ∧ x%9=z%9 := by
    unfold z round
    unfold Deficit at tag
    split at tag <;> split <;> omega
  have low : z≤v := Nat.sub_le _ _
  rw [← digEq _ (by omega)]
  exact Envelope.sameBlock g.1 g.2 (by omega)

theorem ceiling {m : Nat} (mode : Mode c p) (ok : test H (Cap m)=true)
    (hi : Cap m<1000) (le : 9*m≤H) : ∃ f, Ceiling c p m f := by
  have words (d : Nat) : ∃ f : Nat → Nat, f 100=Cap m ∧ (∀ i≤100, f i≤Cap m) ∧
      ∀ i<100, f i=next c p H (d%9) i (f (i+1)) := by
    apply sound
    have check := List.all_eq_true.mp ok (d%9) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,Bool.and_eq_true] at check
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact check.1.1
    · exact check.1.2
    exact check.2
  let f := fun d => Classical.choose (words d)
  have spec (d : Nat) : f d 100=Cap m ∧ (∀ i≤100, f d i≤Cap m) ∧
      ∀ i<100, f d i=next c p H (d%9) i (f d (i+1)) := Classical.choose_spec (words d)
  let b := fun j => f (j/100) (j%100)
  have bd (j : Nat) : b j≤Cap m := (spec _).2.1 _ (by omega)
  have digit (j : Nat) : j/100%9+dig (j%100)≤D.s j := by
    have a : D.s j=D.s (j/100)+D.s (j%100) := D.splitDigit j 2
    rw [a,← digEq _ (by omega),residue (j/100)]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨b,bd,?_,?_⟩
  · intro j
    have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
    have := digit j
    dsimp only [next] at eq;omega
  intro j x hx phase
  have same : b (j+1)≤f (j/100) (j%100+1) := by
    by_cases last : j%100+1=100
    · rw [last,(spec _).1];exact bd _
    unfold b
    rw [show (j+1)/100=j/100 by omega,show (j+1)%100=j%100+1 by omega]
    exact Nat.le_refl _
  have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
  have g := rounded (Nat.lt_of_le_of_lt ((spec (j/100)).2.1 (j%100+1) (by omega)) hi)
    (Nat.le_trans hx same) phase
  have := digit j
  dsimp only [next] at eq;dsimp only at g;omega

theorem small {m : Nat} (mode : Mode c p) (hm : 2≤m) (small : m≤13) :
    Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  obtain ⟨a,b,g⟩ := checks
  by_cases two : m=2
  · subst m;exact ⟨by decide,ceiling mode a (by decide) (by decide)⟩
  by_cases three : m=3
  · subst m;exact ⟨by decide,ceiling mode b (by decide) (by decide)⟩
  have lim : 10000≤10^m := D.pow_mono (by omega : 4≤m)
  have eq : Cap m=180 := by rw [Cap,if_neg two,if_neg three,if_pos small]
  exact ⟨by omega,ceiling (H:=117) mode (by rw [eq];exact g) (by omega) (by omega)⟩

end Short
end Classification.Decimal.PairCycle

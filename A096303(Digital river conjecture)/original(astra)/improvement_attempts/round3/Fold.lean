/- The five local steps in the first descent. Only the two digit laws
   are assumed. No table of starting states or computed orbit is used. -/
namespace Round3

def fold (s : Nat → Nat) (x : Int) : Int :=
  if x < 0 then x + 6 - (s (-1-x).toNat : Int)
  else x - 5 + (s x.toNat : Int)

def pair (f : Int → Int) (x : Int) := f (f x) + 1

def hole (x : Int) : Prop :=
  -5 ≤ x ∧ x ≤ 5 ∧ x ≠ -4 ∧ x ≠ -1 ∧ x ≠ 1 ∧ x ≠ 4

def target (x : Int) : Prop := x = -4 ∨ x = 3 ∨ x = 4

-- The algebraic reason for synchronization. No digit function appears here.
theorem collapse (f : Int → Int)
    (gap : ∀ x, -5 ≤ x → x ≤ 5 → hole (f x))
    (left : ∀ x, -5 ≤ x → x ≤ 5 → f x = -3 → x = 1)
    (right : ∀ x, -5 ≤ x → x ≤ 5 → f x = 5 → x = -1)
    (zero : ∀ x, target x → f x = 0) (origin : f 0 = -5)
    (unit : ∀ x, x = -1 ∨ x = 1 → pair f x = 3)
    (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    f (pair f (pair f x)) + 1 = 1 := by
  have h := gap x lo hi
  have g := gap (f x) h.1 h.2.1
  have l := left (f x) h.1 h.2.1
  have r := right (f x) h.1 h.2.1
  have image : target (pair f x) ∨ pair f x = -1 ∨ pair f x = 1 := by
    unfold pair target
    unfold hole at h g
    omega
  have trapped : target (pair f (pair f x)) := by
    rcases image with a | a
    · left
      change f (f (pair f x)) + 1 = -4
      rw [zero _ a, origin]; rfl
    · exact Or.inr (Or.inl (unit _ a))
  rw [zero _ trapped]; rfl

variable (s : Nat → Nat)
  (even : ∀ n, s (2*n) = s n)
  (odd : ∀ n, s (2*n+1) = s n + 1)
  (base : s 0 = 0)

include even odd base

-- For n ≤ 5 the high part n/2 has at most one set bit.
theorem digit (n : Nat) (hn : n ≤ 5) :
    s n = n % 2 + (if n < 2 then 0 else 1) := by
  have one : s 1 = 1 := by have h := odd 0; rw [base] at h; exact h
  have two : s 2 = 1 := by have h := even 1; rw [one] at h; exact h
  have high : s (n/2) = if n < 2 then 0 else 1 := by
    split
    · rw [show n/2 = 0 by omega, base]
    · rcases (show n/2 = 1 ∨ n/2 = 2 by omega) with h | h
      · rw [h, one]
      · rw [h, two]
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · have e := even (n/2); rw [← h] at e; omega
  · have e := odd (n/2); rw [← h] at e; omega

theorem merge (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    fold s (pair (fold s) (pair (fold s) x)) + 1 = 1 := by
  have small (y : Int) (a : -5 ≤ y) (b : y ≤ 5) :
      hole (fold s y) ∧ (fold s y = -3 → y = 1) ∧
      (fold s y = 5 → y = -1) ∧ (target y → fold s y = 0) := by
    unfold fold hole target
    split
    · rw [digit s even odd base (-1-y).toNat (by omega)]
      split <;> omega
    · rw [digit s even odd base y.toNat (by omega)]
      split <;> omega
  apply collapse (fold s) (fun y a b => (small y a b).1)
    (fun y a b => (small y a b).2.1) (fun y a b => (small y a b).2.2.1)
    _ _ _ x lo hi
  · intro y hy
    exact (small y (by unfold target at hy; omega) (by unfold target at hy; omega)).2.2.2 hy
  · change (0 : Int) - 5 + (s 0 : Int) = -5
    rw [base]; rfl
  · have a : fold s (-1) = 5 := by
      change (-1 : Int) + 6 - (s 0 : Int) = 5
      rw [base]; rfl
    have b : fold s 1 = -3 := by
      change (1 : Int) - 5 + (s 1 : Int) = -3
      rw [digit s even odd base 1 (by omega)]; rfl
    have c : fold s 5 = 2 := by
      change (5 : Int) - 5 + (s 5 : Int) = 2
      rw [digit s even odd base 5 (by omega)]; rfl
    have d : fold s (-3) = 2 := by
      change (-3 : Int) + 6 - (s 2 : Int) = 2
      rw [digit s even odd base 2 (by omega)]; rfl
    intro y hy
    unfold pair
    rcases hy with rfl | rfl
    · rw [a, c]; rfl
    · rw [b, d]; rfl

-- Local equation (3), written with the actual clock.
def step (n : Nat) (x : Int) : Int :=
  if x < 0 then x - (s (-1-x).toNat : Int) + s n
  else x + (s x.toNat : Int) - 11 + s n

def five (n : Nat) (x : Int) : Int :=
  step s (n+4) (step s (n+3) (step s (n+2) (step s (n+1) (step s n x))))

omit even odd base in
theorem translate (n : Nat) (x : Int) :
    step s n x = fold s x + ((s n : Int) - 6) := by
  unfold step fold
  split <;> omega

omit base in
theorem clock (q : Nat) (hq : s q = 5) :
    s (8*q+2) = 6 ∧ s (8*q+3) = 7 ∧ s (8*q+4) = 6 ∧
    s (8*q+5) = 7 ∧ s (8*q+6) = 7 := by
  have a := even q
  have b := odd q
  have c := odd (2*q)
  have d := even (2*q+1)
  have e := odd (2*q+1)
  have f := even (2*(2*q)+1)
  have g := odd (2*(2*q)+1)
  have h := even (2*(2*q+1))
  have i := odd (2*(2*q+1))
  have j := even (2*(2*q+1)+1)
  rw [show 8*q+2 = 2*(2*(2*q)+1) by omega, show 8*q+3 = 2*(2*(2*q)+1)+1 by omega,
      show 8*q+4 = 2*(2*(2*q+1)) by omega, show 8*q+5 = 2*(2*(2*q+1))+1 by omega,
      show 8*q+6 = 2*(2*(2*q+1)+1) by omega]
  omega

theorem aligned (q : Nat) (hq : s q = 5) (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    five s (8*q+2) x = 1 := by
  obtain ⟨a,b,c,d,e⟩ := clock s even odd q hq
  unfold five
  simp only [translate, Nat.add_assoc]
  change fold s (fold s (fold s (fold s (fold s x + ((s (8*q+2) : Int)-6)) +
      ((s (8*q+3) : Int)-6)) + ((s (8*q+4) : Int)-6)) + ((s (8*q+5) : Int)-6)) +
      ((s (8*q+6) : Int)-6) = 1
  rw [a,b,c,d,e]
  simp only [show ((6 : Nat) : Int) - 6 = 0 by rfl, Int.add_zero]
  exact merge s even odd base x lo hi

theorem at1930 (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) : five s 1930 x = 1 := by
  have hp : s 241 = 5 := by
    change s (2*(2*(2*(2*(2*(2*(2*(2*0+1)+1)+1)+1))))+1) = 5
    simp only [odd, even, base] <;> rfl
  exact aligned s even odd base 241 hp x lo hi

#print axioms collapse
#print axioms merge
#print axioms at1930
end Round3

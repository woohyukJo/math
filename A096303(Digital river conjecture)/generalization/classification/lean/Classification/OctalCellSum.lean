import Classification.OctalCellState
namespace Classification.Octal.Cell

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

variable {h i j x y n k a M : Nat} {f g : Nat → Nat}

theorem add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

theorem times (u : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => u*f i) n=u*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem mono (le : ∀ i<n, f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun _ h => le _ (by omega))) (le n (by omega))

theorem extendTotal (f : Nat → Nat) (le : n≤k) : total f n≤total f k := by
  induction k with
  | zero => rw [show n=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases eq : n=k+1
    · rw [eq];exact Nat.le_refl _
    rw [total];have := ih (by omega);omega

theorem truncate (le : k≤n) (empty : ∀ i, k≤i → i<n → f i=0) :
    total f n=total f k := by
  induction n with
  | zero => rw [show k=0 by omega]
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq]
    rw [total,empty n (by omega) (by omega),Nat.add_zero]
    exact ih (by omega) (fun i a b => empty _ a (by omega))

theorem sumSide (h i x n : Nat) : total (side h i x) n≤5000*wt h i := by
  induction n with
  | zero => simp only [total];omega
  | succ n ih =>
    rw [total,side]
    split
    next eq =>
      have t : total (side h i x) n=total (side h i x) 0 := by
        apply truncate (Nat.zero_le _)
        intro t _ ht
        rw [side,if_neg (by omega)]
      rw [t,total];omega
    omega

theorem allSkip (ha : a=1 ∨ a=2) (lim : n≤8^h)
    (step : y+O.s i≤x+O.s x+(a+1)) (gap : 4096*(n+k)≤y) :
    2^k*total (skip h i x y) n≤20*wt h i := by
  induction n generalizing k with
  | zero => rw [total,Nat.mul_zero];omega
  | succ n ih =>
    have prev := ih (k:=k+1) (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at prev
    have extra : 2^k*skip h i x y n≤10*wt h i := by
      rw [skip]
      split
      next e =>
        by_cases good : Good n
        · rw [goodMass good]
          have := good x e.1
          exact skipRate (O.lowDigits h _ lim) (by omega)
        rw [mass,if_neg good,Nat.mul_zero,Nat.mul_zero];omega
      rw [Nat.mul_zero];omega
    rw [total,Nat.mul_add];omega

theorem sumSkip (ha : a=1 ∨ a=2) (lim : n≤8^h)
    (step : y+O.s i≤x+O.s x+(a+1)) :
    total (skip h i x y) n≤20*wt h i := by
  let k := min n (y/4096)
  have z : ∀ t, k≤t → t<n → skip h i x y t=0 := by
    intro t l u
    rw [skip,if_neg (by unfold k at *;omega)]
  rw [truncate (Nat.min_le_left _ _) z]
  have g := allSkip (h:=h) (n:=k) (k:=0) ha (by unfold k;omega) step (by unfold k;omega)
  rwa [Nat.pow_zero,Nat.one_mul] at g

end Classification.Octal.Cell

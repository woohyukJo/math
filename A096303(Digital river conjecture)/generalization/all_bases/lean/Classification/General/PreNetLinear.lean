import Classification.General.PreNetBoundary
import Classification.General.ShiftedPortion

/-! Away from carries the displacement is approximated by a sum of translated digit sums. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

def guard (x w t : Nat) := ∃ i<n+1, danger (b^(2*w)) (b^w) (P.V i x+t)
def anchor (x : Nat) := P.a+total P.shift (n+1)+digits b x
def bank (x : Nat) (i : Nat) := P.V (i+1) x

theorem same (hb : 2≤b) (ok : P.clean x s) (size : coeff b n*s ≤ b^w)
    (safe : ¬P.guard x w t) (hu : u<b^s) (l : u≤t+b^w) (r : t≤u+b^w)
    (hi : i≤n) :
    P.V i (x+u)/b^(2*w)=(P.V i x+t)/b^(2*w) := by
  have z := P.change hb (i:=i) (by omega) (x:=x+u) (by have := ok.1;omega)
    ok.1 (s:=s) (fun j h => ok.2.2.1 j (by omega) u hu)
  have lim := cost (s:=s) (b:=b) (n:=n) (i:=i) (by omega)
  exact no_carry (Nat.pow_pos (by omega : 0<b)) (M:=b^w)
    (fun a => safe ⟨i,by omega,a⟩) (by omega) (by omega)

theorem nearby (hb : 2≤b) (ok : P.clean x s) (size : coeff b n*s ≤ b^w)
    (safe : ¬P.guard x w t) (ht : t<b^s) (hu : u<b^s) (l : u≤t+b^w) (r : t≤u+b^w) :
    (P.R (x+u)-P.R (x+t)).natAbs ≤ coeff b n*w := by
  have low := ok.1
  have z := P.change hb (Nat.le_refl _) (x:=x+u) (y:=x+t) (by omega) (by omega)
    (s:=w) (fun i h => (P.same hb ok size safe hu l r (by omega)).trans
      (P.same hb ok size safe ht (by omega) (by omega) (by omega)).symm)
  unfold R
  have := cost (s:=w) (b:=b) (n:=n) (i:=n+1) (by omega)
  omega

private theorem total_diff (h : ∀ i<n, (f i-g i).natAbs ≤ M) :
    (total f n-total g n).natAbs ≤ n*M := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i h' => h i (by omega))
    have := h n (by omega)
    rw [total,total,Nat.succ_mul];omega

theorem linear (hb : 2≤b) (ok : P.clean x s) (size : coeff b n*s ≤ b^w)
    (safe : ¬P.guard x w t) (ht : t<b^s) :
    (P.R (x+t)-P.anchor x-score b n (P.bank x) t).natAbs ≤ coeff b n*w := by
  have a := Matched.digits_remove hb ok.2.1 (t:=x+t) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at a
  have z := total_diff (n:=n) (M:=2*(b*w))
    (f:=fun i => (digits b (P.V (i+1) (x+t)):Int))
    (g:=fun i => (digits b (P.bank x i+t):Int))
    (fun i h => local_digits hb (P.same hb ok size safe ht (by omega) (by omega) h))
  have := cost (s:=w) (b:=b) (n:=n) (i:=n) (by omega)
  rw [P.identity (by have := ok.1;omega),a]
  unfold anchor score
  omega
end Model

end Classification.General.PreNearby.Spread

import Classification.General.PreNetChunk

/-! The saving of one part in s absorbs both translations and contaminated children. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

variable {F : Int → Prop}

theorem descend (hb : 2≤b) (hk : 0<k) (ok : P.clean x s) (step : Scale b n k s w)
    (ih : ∀ y, P.clean y w → P.fraction F y w k) : P.fraction F x s k := by
  have pw := step.pos
  have kw : 1≤k*w := Nat.mul_pos hk pw
  have pos := Nat.pow_pos (n:=w) (by omega : 0<b)
  have fee := step.cost
  have small := Nat.mul_le_mul_right (coeff b n*s) (Nat.mul_le_mul_left 4 kw)
  rw [Nat.mul_one] at small
  have width : 2*(coeff b n*s)<b^(2*w) :=
    Nat.lt_of_lt_of_le (by omega : 2*(coeff b n*s)<b^w)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have dv := Nat.pow_dvd_pow b (show w≤s by have := step.half;omega)
  have eq := Nat.div_mul_cancel dv
  have sum : 4*(k*w)*chunk F (P.Y x) (b^s) + 3*b^s ≤
      (4*w)*b^s + 4*(k*w)*count (P.bad x s w) (b^s) := by
    suffices ∀ j<b^s/b^w, 4*(k*w)*chunk F (P.Y x+↑(j*b^w)) (b^w)+3*b^w ≤
        4*w*b^w + 4*(k*w)*count (fun i => P.bad x s w (j*b^w+i)) (b^w) by
      have := sum_blocks (P:=P.bad x s w) this
      rwa [eq] at this
    intro j hj
    have fit := Nat.mul_le_mul_right (b^w) hj
    rw [eq,Nat.succ_mul] at fit
    by_cases clean : P.clean (x+j*b^w) w
    · have motion := P.motion hb ok (i:=j*b^w) (by omega)
      have transfer := Spread.shift F (z:=P.Y x+↑(j*b^w)) (v:=P.Y (x+j*b^w))
        (M:=coeff b n*s) (by omega) (b^w)
      have price := Nat.mul_le_mul_left (4*(k*w)) transfer
      rw [Nat.mul_add,Nat.mul_assoc 4,Nat.mul_assoc 4] at price
      have finer := ih _ clean
      unfold fraction at finer
      rw [Nat.mul_assoc 4,Nat.mul_assoc 4 w]
      omega
    have all : ∀ i<b^w, P.bad x s w (j*b^w+i) := by
      intro i hi
      apply Classical.byContradiction
      exact fun h => clean (P.child hb ok (by omega) width dv (Nat.dvd_mul_left _ _) fit
        (by omega) (by omega) h)
    rw [full_count (P:=fun i => P.bad x s w (j*b^w+i)) all]
    have bound := Nat.mul_le_mul_left (4*(k*w)) (cap F (P.Y x+↑(j*b^w)) (b^w))
    have := Nat.mul_le_mul_right (b^w) (by omega : 3≤4*w)
    omega
  have few := P.rare hb step x
  apply scaled step.half pw
  rw [Nat.mul_assoc 4,Nat.mul_assoc 4 w] at sum
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2 w]
  omega

def Seeds (F : Int → Prop) (N : Nat) :=
  ∀ x ≥ P.lower, ∃ t≤N, F (P.Y (x+t))

theorem interior (hb : 2≤b) (hk : 0<k) (seeds : P.Seeds F N) :
    ∃ L, ∀ s>N, ∀ x, P.clean x s → P.fraction (holes F L) x s k := by
  obtain ⟨S,sc⟩ := scales hb n k N
  refine ⟨coeff b n*S+N+b^S,?_⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs x ok
    by_cases big : S<s
    · obtain ⟨w,hw,step⟩ := sc s big
      exact P.descend hb hk ok step
        (ih w (by have := step.half;omega) hw)
    obtain ⟨t,ht,hit⟩ := seeds x ok.1
    have mov := P.motion hb ok (i:=t) (Nat.lt_trans (by omega) (pow_grows hb s))
    have := Nat.mul_le_mul_left (coeff b n) (Nat.le_of_not_gt big)
    have := Nat.pow_le_pow_right (by omega : 0<b) (Nat.le_of_not_gt big)
    unfold fraction
    rw [no_holes hit (by omega),Nat.mul_zero,Nat.zero_add]
    exact Nat.le_mul_of_pos_left _ (by omega)

end Model

end Classification.General.PreNearby.Spread

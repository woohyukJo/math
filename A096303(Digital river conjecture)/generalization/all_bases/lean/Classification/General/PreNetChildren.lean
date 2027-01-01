import Classification.General.PreNetLinear

/-! If a subblock is not clean, every one of its points is either near a carry or near the unique possible displacement boundary. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

def cut (D M : Nat) (z : Int) := ((z-M).toNat/D+1)*D

theorem separate {z v a : Int} (wide : 2*M<D) (hv : (v-z).natAbs ≤ M)
    (ha : (a-z).natAbs ≤ M) (near : (a-v).natAbs ≤ L)
    (off : L < (v-↑(cut D M z)).natAbs) :
    a.toNat/D=v.toNat/D := by
  let q := (z-M).toNat/D
  have h : q*D ≤ (z-M).toNat := Nat.div_mul_le_self _ _
  have h' : (z-M).toNat < (q+1)*D := by
    have := Nat.mod_lt (z-M).toNat (by omega : 0<D)
    have := Nat.div_add_mod (z-M).toNat D
    rw [Nat.succ_mul,Nat.mul_comm]
    unfold q;omega
  change L < (v-↑((q+1)*D)).natAbs at off
  by_cases small : v < (↑((q+1)*D):Int)
  · have l : a.toNat/D=q := Nat.div_eq_of_lt_le (by omega) (by omega)
    have r : v.toNat/D=q := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact l.trans r.symm
  have hi : (q+1+1)*D=(q+1)*D+D := Nat.succ_mul _ _
  have l : a.toNat/D=q+1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have r : v.toNat/D=q+1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  exact l.trans r.symm

def focus (x s w : Nat) := (cut (b^(2*w)) (coeff b n*s) (P.R x):Int)-P.anchor x
def bad (x s w t : Nat) := P.guard x w t ∨
  (score b n (P.bank x) t-P.focus x s w).natAbs ≤ 2*(coeff b n*w)

theorem child (hb : 2≤b) (ok : P.clean x s) (size : coeff b n*s ≤ b^w)
    (width : 2*(coeff b n*s)<b^(2*w)) (div : b^w ∣ b^s)
    (align : b^w ∣ y) (fit : y+b^w≤b^s)
    (lo : y≤t) (hi : t<y+b^w) (good : ¬P.bad x s w t) : P.clean (x+y) w := by
  have safe : ¬P.guard x w t := fun h => good (.inl h)
  have pos := Nat.pow_pos (n:=w) (by omega : 0<b)
  have away : coeff b n*w <
      (P.R (x+t)-↑(cut (b^(2*w)) (coeff b n*s) (P.R x))).natAbs := by
    have z := P.linear hb ok size safe (by omega)
    have g : ¬ (score b n (P.bank x) t-P.focus x s w).natAbs ≤ 2*(coeff b n*w) :=
      fun h => good (.inr h)
    unfold focus at g;omega
  have sameR (u : Nat) (l : y≤u) (r : u<y+b^w) :
      (P.R (x+u)).toNat/b^(2*w)=(P.R (x+t)).toNat/b^(2*w) := by
    have cost' := cost (b:=b) (n:=n) (i:=n+1) (s:=s) (by omega)
    exact separate width
      (Nat.le_trans (P.varying hb ok.1 ok.2.2.1 (by omega)) cost')
      (Nat.le_trans (P.varying hb ok.1 ok.2.2.1 (by omega)) cost')
      (P.nearby hb ok size safe (by omega) (by omega) (by omega) (by omega)) away
  refine ⟨by have := ok.1;omega,Nat.dvd_add (Nat.dvd_trans div ok.2.1) align,?_,?_⟩
  · intro i h u g
    rw [Nat.add_assoc]
    exact (P.same hb ok size safe (by omega) (by omega) (by omega) h).trans
      (P.same hb ok size safe (by omega) (by omega) (by omega) h).symm
  intro u g
  rw [Nat.add_assoc]
  exact (sameR _ (by omega) (by omega)).trans (sameR _ (by omega) (by omega)).symm

end Model

end Classification.General.PreNearby.Spread

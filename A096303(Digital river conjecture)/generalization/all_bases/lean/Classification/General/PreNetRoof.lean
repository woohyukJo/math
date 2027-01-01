import Classification.General.PreNetExtent

/-! In a short union of aligned blocks, the only loss at the largest scale occurs near a boundary of double digit length. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

variable {p s : Nat} {F : Int → Prop}

theorem cleans (bd : P.Bound p M) (low : P.lower≤b^s) (sm : M≤b^s)
    (big : 2≤b^s) (al : b^s ∣ x) (lim : x+b^s≤3*b^p)
    (ht : t<b^s) (safe : ¬danger (b^s*b^s) (b^s) (x+t)) :
    P.clean x s := by
  have sq : b^s<b^s*b^s := Nat.lt_of_lt_of_le (by omega : b^s<2*b^s)
      (Nat.mul_le_mul_right _ big)
  have start : P.lower≤x := by
    have := Nat.mod_le (x+t) (b^s*b^s)
    have h : ¬(x+t)%(b^s*b^s)<2*b^s := fun h => safe (.inl h)
    omega
  have base := bd x start (by omega)
  refine ⟨start,al,?_,?_⟩
  · intro i hi u hu
    have a := (bd (x+u) (by omega) (by omega)).1 i hi
    have c := base.1 i hi
    rw [square]
    have pos : 0<b^s*b^s := by omega
    exact (no_carry pos safe (y:=P.V i (x+u)) (by omega) (by omega)).trans
      (no_carry pos safe (y:=P.V i x) (by omega) (by omega)).symm
  intro u hu
  have h := (bd (x+u) (by omega) (by omega)).2.1
  have g := base.2.1
  rw [square,Nat.div_eq_of_lt (by omega : (P.R (x+u)).toNat < b^s*b^s),
    Nat.div_eq_of_lt (by omega : (P.R x).toNat < b^s*b^s)]

theorem count_prefix {P : Nat → Prop} (le : m≤n) : count P m ≤ count P n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [join];omega

theorem roof (hk : 0<k) (hs : 0<s) (bd : P.Bound p M)
    (low : P.lower≤b^s) (sm : 4*k*M≤b^s) (big : 2≤b^s)
    (al : b^s ∣ x) (lim : x+m*b^s≤3*b^p) (short : m*b^s≤b^s*b^s)
    (inner : ∀ y, P.clean y s → P.fraction F y s (4*k)) :
    4*k*chunk F x (m*b^s) ≤ 2*(m*b^s)+4*k*(4*b^s) := by
  let E := fun i => danger (b^s*b^s) (b^s) (x+i)
  have h := sum_blocks (n:=m) (m:=b^s) (F:=F) (P:=E)
    (c:=4*k) (a:=0) (d:=2) (e:=4*k) (z:=x)
  have h' : 4*k*chunk F x (m*b^s)+0*(m*b^s) ≤ 2*(m*b^s)+4*k*count E (m*b^s) := by
    apply h
    intro j hj
    have fit := Nat.mul_le_mul_right (b^s) hj
    rw [Nat.succ_mul] at fit
    rw [← Int.ofNat_add,Nat.zero_mul,Nat.add_zero]
    by_cases ok : P.clean (x+j*b^s) s
    · have a := inner _ ok
      unfold fraction at a
      rw [Nat.mul_right_comm] at a
      have bnd := Nat.le_of_mul_le_mul_right
        (show 4*k*chunk F (P.Y (x+j*b^s)) (b^s)*s ≤ b^s*s by
          rw [Nat.mul_comm (b^s) s];omega) hs
      have move := (bd (x+j*b^s) ok.1 (by omega)).2.2
      have g := Nat.mul_le_mul_left (4*k) (Spread.shift F (v:=P.Y (x+j*b^s))
        (z:=↑(x+j*b^s)) (M:=M) (by omega) (b^s))
      rw [Nat.mul_add] at g
      omega
    have all : ∀ i<b^s, E (j*b^s+i) := by
      intro i hi
      apply Classical.byContradiction
      intro good
      have le := Nat.le_mul_of_pos_left M (by omega : 0<4*k)
      apply ok
      apply P.cleans bd low (by omega) big (Nat.dvd_add al (Nat.dvd_mul_left _ _))
        (by omega) hi
      rw [Nat.add_assoc];exact good
    rw [full_count (P:=fun i => E (j*b^s+i)) all]
    have := Nat.mul_le_mul_left (4*k) (cap F (↑(x+j*b^s)) (b^s))
    omega
  have sparse : count E (m*b^s) ≤ 4*b^s :=
    Nat.le_trans (count_prefix short) (band _ _ (Nat.mul_pos (by omega) (by omega)) x)
  have := Nat.mul_le_mul_left (4*k) sparse
  omega
end Model

end Classification.General.PreNearby.Spread

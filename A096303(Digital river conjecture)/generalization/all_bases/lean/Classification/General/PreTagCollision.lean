import Classification.General.PreTagDifference

/-! A collision at unequal leads. First evaluate the two invariant
remainders with a short field to obtain the phase congruence. Then
choose the width of the field so that the next ordinary step merges
the two paths. Injectivity of the stabilized permutation rules it out. -/
namespace Classification.General.PreTag
open PreTerminal Matched

variable {b a k K m w E R U X f j L N i : Nat} {r : Obstruction.Row}
    {allow : Int → Prop} {c y : Mark} {P : Mark → Prop} {x z : Nat → Nat}

private theorem congruence (hb : 2 ≤ b) (pack : Packed b k w R U X)
    (left : Left b a w R U c f) (right : Right b a w R U y j)
    (one : Window b a k c x) (two : Window b a k y z)
    (same : stamp b a c=stamp b a y) : b-1 ∣ f+j := by
  have low := left pack one
  have high := right pack two
  have tag := one.phase hb (by decide : 2 ≤ 3)
  rw [same,← two.phase hb (by decide : 2 ≤ 3)] at tag
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp tag.symm
  rw [show Chart.phase a ⟨T b k+2,z (T b k+2)⟩-Chart.phase a ⟨T b k+2,x (T b k+2)⟩ =
    ↑(f+j : Nat) by simp only [Chart.phase]; omega,← Int.ofNat_emod] at eq
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem merge (hb : 2 ≤ b) (pack : Packed b k w R U X)
    (left : Left b a w R U c f) (right : Right b a w R U y j)
    (one : Window b a k c x) (two : Window b a k y z)
    (sep : Apart b k c y x z) (lt : f < b^w) (rt : j < b^w)
    (hit : F b (X-f) = F b (X+j)) : False := by
  have low := left pack one
  have high := right pack two
  have := pack.high
  have := pack.large
  have apart := sep.split one two (t:=T b k+2) (by omega) (by omega) (by omega)
  rw [show x (T b k+2)=Y b k+(X-f) by omega,high,Nat.add_assoc] at apart
  exact split_above hb (by omega) (by omega) apart hit

theorem Fixed.unequal (h : Fixed b a allow L U N P) (hb : 3 ≤ b)
    (pc : P c) (py : P y) (ny : ¬ Zero y)
    (lt : y.lead < c.lead) (same : stamp b a c=stamp b a y) : False := by
  let budget := F b c.gain+F b y.gain+F b (y.miss-1)
  obtain ⟨w,E,R,V,J,s,size,top,trail,all⟩ := scales hb lt a (N+3) budget
  unfold budget at size
  have kind := h.kind pc
  have ne : c ≠ y := by intro bad; rw [bad] at lt; omega
  obtain ⟨f,large,small,left⟩ := s.left (c:=c) rfl (by omega) (by omega)
  obtain ⟨j,tiny,right⟩ := s.right (c:=y) rfl (h.kind py) ny (by omega) (by omega)
  have dv : b-1 ∣ f+j := by
    obtain ⟨k,hk,pack⟩ := all w (Nat.le_refl _)
    obtain ⟨x,z,one,two,_⟩ := h.separate s.hb hk pc py ne
    exact congruence s.hb pack left right one two same
  obtain ⟨q,width,room⟩ := field s.hb (by omega : 1 ≤ f) dv
  have enough : w ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    have := s.delta
    omega
  have space := Nat.pow_le_pow_right (by omega : 0 < b) enough
  have hit := carry s.hb (by omega : 1 ≤ f) top trail (by omega) (by omega) width
  obtain ⟨k,hk,pack⟩ := all q enough
  obtain ⟨x,z,one,two,sep⟩ := h.separate s.hb hk pc py ne
  exact merge s.hb pack left right one two sep small tiny hit

/-- On each tag there is at most one mark among the misses and
strictly positive leads combined. No zero-lead restriction is used. -/
theorem Fixed.thin (h : Fixed r.b a (Group r i) L U N P)
    (hr : r ∈ Obstruction.rows) : Thin r.b a P := by
  intro c y pc py nc ny same
  have base := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  by_cases eq : c.lead=y.lead
  · exact h.equal hr pc py nc ny eq same
  rcases Nat.le_total c.lead y.lead with left | right
  · exact False.elim (h.unequal hb py pc nc (by omega) same.symm)
  exact False.elim (h.unequal hb pc py ny (by omega) same)

end Classification.General.PreTag

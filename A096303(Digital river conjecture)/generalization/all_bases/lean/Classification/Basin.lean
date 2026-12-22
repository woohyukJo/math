import Classification.Binary
import Classification.Odd
import ZeroCycle
import ZeroCycle.Short

namespace Classification

/-- The shifted residue reaches zero under repeated doubling. -/
def ZeroBasin (b d x : Nat) := ∃ i : Nat, b-1 ∣ 2^i*(x+d)

theorem zeroTerm (b : Nat) (hb : 2≤b) (d x : Nat) :
    ZeroBasin b d x ↔ ∃ i, b-1 ∣ term b d x i+d := by
  simp only [ZeroBasin,Nat.dvd_iff_mod_eq_zero,shifted hb]

theorem basinClosed {b d x y : Nat} (hb : 2≤b) (e : Meet b d x y)
    (p : ZeroBasin b d x) : ZeroBasin b d y := by
  obtain ⟨i,j,h⟩ := e
  obtain ⟨k,l⟩ := p
  have u := shifted hb d x i
  rw [h,shifted hb] at u
  have a := Nat.dvd_mul_left_of_dvd l (2^i)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm i k,Nat.pow_add,Nat.mul_assoc] at a
  refine ⟨k+j,?_⟩
  rw [Nat.dvd_iff_mod_eq_zero,Nat.pow_add,Nat.mul_assoc,← Nat.mul_mod_mod,u,Nat.mul_mod_mod]
  exact Nat.mod_eq_zero_of_dvd a

theorem termShort (b : Nat) (hb : 6≤b) (ub : b≤16) (d x i : Nat) :
    term b d x i=ZeroCycle.Short.Radix.iter ((ZeroCycle.Short.radix b hb ub).T d) i x := by
  let R := ZeroCycle.Short.radix b hb ub
  apply term_eq (b:=R.b) R.nontriv R.s_zero R.s_div (f:=R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro n z
  rw [ZeroCycle.Short.Radix.iter_add _ n 1]
  rfl

theorem termWide (b : Nat) (hb : 17≤b) (d x i : Nat) :
    term b d x i=ZeroCycle.Radix.iter ((ZeroCycle.radix b hb).T d) i x := by
  let R := ZeroCycle.radix b hb
  apply term_eq (b:=R.b) R.nontriv R.s_zero R.s_div (f:=R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro n z
  rw [ZeroCycle.Radix.iter_add _ n 1]
  rfl

theorem zeroBasin (b : Nat) (hb : 2≤b) (d x y : Nat)
    (hx : Permitted d x) (hy : Permitted d y)
    (px : ZeroBasin b d x) (py : ZeroBasin b d y) : Meet b d x y := by
  by_cases h : 17≤b
  · obtain ⟨i,j,e⟩ := (ZeroCycle.radix b h).basin d x y hx hy px py
    exact ⟨i,j,by rw [termWide b h,termWide b h,e]⟩
  by_cases u : 6≤b
  · have l : b≤16 := by omega
    obtain ⟨i,j,e⟩ := (ZeroCycle.Short.radix b u l).basin d x y hx hy px py
    exact ⟨i,j,by rw [termShort b u l,termShort b u l,e]⟩
  rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega) with rfl|rfl|rfl|rfl
  · exact base2 d x y hx hy
  · exact base3 d x y hx hy
  · obtain ⟨i,l⟩ := px
    obtain ⟨j,r⟩ := py
    exact (base4 d x y hx hy).mpr (iff_of_true
      ((Quaternary.powTwo _ i).mp (Nat.mod_eq_zero_of_dvd l))
      ((Quaternary.powTwo _ j).mp (Nat.mod_eq_zero_of_dvd r)))
  exact base5 d x y hx hy

theorem zeroClass (b : Nat) (hb : 2≤b) (d x y : Nat)
    (hx : Permitted d x) (hy : Permitted d y) (px : ZeroBasin b d x) :
    Meet b d x y ↔ ZeroBasin b d y :=
  ⟨fun e => basinClosed hb e px,zeroBasin b hb d x y hx hy px⟩

theorem aligned (b : Nat) (hb : 2≤b) (d x y : Nat)
    (hx : Permitted d x) (hy : Permitted d y)
    (px : b-1 ∣ x+d) (py : b-1 ∣ y+d) : Meet b d x y :=
  zeroBasin b hb d x y hx hy ⟨0,by simpa using px⟩ ⟨0,by simpa using py⟩

theorem basinOdd {b d x a m : Nat} (factor : b-1=2^a*m) (odd : m%2=1) :
    ZeroBasin b d x ↔ m ∣ x+d := by
  constructor
  · rintro ⟨i,h⟩
    rw [factor] at h
    have z := Nat.dvd_trans (Nat.dvd_mul_left m (2^a)) h
    clear h
    induction i with
    | zero => simpa using z
    | succ i ih =>
      obtain ⟨k,e⟩ := z
      rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc] at e
      have even : k%2=0 := by
        have := Nat.mul_mod m k 2
        rw [← e,odd,Nat.one_mul] at this
        omega
      apply ih
      refine ⟨k/2,?_⟩
      have t : m*k=2*(m*(k/2)) := by
        rw [Nat.mul_left_comm 2 m,show 2*(k/2)=k by omega]
      omega
  intro h
  exact ⟨a,by rw [factor];exact Nat.mul_dvd_mul_left _ h⟩

theorem oddClass (b : Nat) (hb : 2≤b) (d a m x y : Nat) (factor : b-1=2^a*m)
    (odd : m%2=1) (hx : Permitted d x) (hy : Permitted d y) (px : m ∣ x+d) :
    Meet b d x y ↔ m ∣ y+d :=
  (zeroClass b hb d x y hx hy ((basinOdd factor odd).mpr px)).trans (basinOdd factor odd)

/-- Positive decimal starts reaching the river of 9. -/
theorem decimal (x : Nat) (hx : 0<x) : Meet 10 0 9 x ↔ 9 ∣ x :=
  oddClass 10 (by decide) 0 0 9 9 x (by decide) (by decide) (.inr (by decide))
    (.inr hx) (by decide)

/-- The zero class is nonempty at every drift. -/
theorem zeroRepresentative (b : Nat) (hb : 2≤b) (d : Nat) :
    ∃ x, 0<x ∧ ZeroBasin b d x ∧ ∀ y, Permitted d y → (Meet b d x y ↔ ZeroBasin b d y) := by
  let x := (b-1)*(d+1)-d
  have l := Nat.le_mul_of_pos_left (d+1) (by omega : 0<b-1)
  have h : 0<x := by unfold x;omega
  have p : ZeroBasin b d x := by
    refine ⟨0,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,show x+d=(b-1)*(d+1) by unfold x;omega]
    exact Nat.dvd_mul_right _ _
  exact ⟨x,h,p,fun y hy => zeroClass b hb d x y (.inr h) hy p⟩

end Classification

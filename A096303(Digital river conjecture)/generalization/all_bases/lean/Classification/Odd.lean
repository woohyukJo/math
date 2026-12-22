import Classification.Core
import Ternary
import Quinary
import Nonary
import Quaternary
import PowerFamily
namespace Classification

/-- Turn a short coalescence region into a global result by adding a
    prefix whose weight accounts for the difference between the drifts. -/
theorem extend (b D e x y : Nat) (h : D=b-1) (hb : 2≤b)
    (s : Nat → Nat) (reach : Nat → Nat → Nat → Prop)
    (enter : ∀ {N W x}, Permitted e x → x≤N → (∀ i<N, s i+e≤W+1) →
      ∃ u≤W, reach e x (N+u))
    (shift : ∀ {p l x J}, reach (e+s p) x J → J<b^l → reach e (p*b^l+x) (p*b^l+J))
    (comp : ∀ {x y z}, reach e x y → reach e y z → reach e x z)
    (ones : ∀ n, ∃ p, s p=n ∧ p<b^n ∧ n≤p)
    (bound : ∀ n i, i<b^n → s i≤D*n)
    (read : ∀ {x J}, reach e x J → ∃ i, term b e x i=J)
    (hx : Permitted e x) (hy : Permitted e y)
    {d l J : Nat} (hd : e<d) (hl : x+y≤b^l) (hj : J<b^l)
    (hit : ∀ u≤D*(d+l), reach d u J) : Meet b e x y := by
  obtain ⟨p,w,sm,lo⟩ := ones (d-e)
  have a := Nat.le_mul_of_pos_left (b^l) (by omega : 0<p)
  have dig (i : Nat) (hi : i<p*b^l) : s i+e≤D*(d+l)+1 := by
    have lt := Nat.lt_trans hi (Nat.mul_lt_mul_of_pos_right sm (Nat.pow_pos (by omega : 0<b) (n:=l)))
    rw [← Nat.pow_add] at lt
    have := bound _ i lt
    have := Nat.le_mul_of_pos_left e (by omega : 0<D)
    rw [show d+l=(d-e+l)+e by omega,Nat.mul_add D (d-e+l)]
    omega
  have both (z : Nat) (hz : Permitted e z) (hu : z≤x+y) : ∃ i, term b e z i=p*b^l+J := by
    obtain ⟨u,r,t⟩ := enter hz (by omega : z≤p*b^l) dig
    exact read (comp t (shift (by rw [show e+s p=d by omega];exact hit u r) hj))
  obtain ⟨i,g⟩ := both x hx (by omega)
  obtain ⟨j,k⟩ := both y hy (by omega)
  exact ⟨i,j,g.trans k.symm⟩

theorem term3 (e x i : Nat) : term 3 e x i=Ternary.iter (Ternary.T e) i x :=
  term_eq (by decide : 2≤3) Ternary.s_zero Ternary.s_eq (f:=Ternary.T e)
    (fun _ => rfl) (fun _ => rfl) (Ternary.iter_succ' _) x i

theorem base3 (e : Nat) : Universal 3 e := by
  intro x y hx hy
  let r := e+x+y
  let h := Ternary.scale (r+1)
  have a : 1094+(r+1)≤h := Ternary.scaleLower (r+1)
  have c := Ternary.linear h (by omega)
  have g := Ternary.grows (2*h+2)
  obtain ⟨J,hj,hit⟩ := Ternary.localCertificate h (by omega)
    (Ternary.arrive (by omega) (Ternary.through r) (Ternary.lastBounds r)) (Ternary.signed r).2
  refine extend 3 2 e x y rfl (by decide) Ternary.s Ternary.Reaches
    (fun hp => Ternary.entry hp) (fun h => Ternary.reaches_prefix h)
    (fun p q => Ternary.reaches_trans p q) (fun i => ⟨_,Ternary.ones_spec i⟩)
    Ternary.s_le_of_lt_pow ?_ hx hy ?_ ?_ hj hit
  · rintro z v ⟨i,t⟩;exact ⟨i,(term3 _ _ _).trans t⟩
  · unfold Ternary.drift;unfold r at a;omega
  unfold r at a;omega

theorem term5 (e x i : Nat) : term 5 e x i=Quinary.iter (Quinary.T e) i x :=
  term_eq (by decide : 2≤5) Quinary.s_zero Quinary.s_eq (f:=Quinary.T e)
    (fun _ => rfl) (fun _ => rfl) (Quinary.iter_succ' _) x i

theorem base5 (e : Nat) : Universal 5 e := by
  intro x y hx hy
  let r := e+x+y
  let h := Quinary.scale (r+1)
  have a : 750+(r+1)≤h := Quinary.scaleLower (r+1)
  have c := Quinary.linear h (by omega)
  have g := Quinary.grows (2*h+2)
  obtain ⟨J,hj,hit⟩ := Quinary.localCertificate h (by omega)
    (Quinary.arrive (by omega) (Quinary.through r) (Quinary.lastBounds r)) (Quinary.signed r).2
  refine extend 5 4 e x y rfl (by decide) Quinary.s Quinary.Reaches
    (fun hp => Quinary.entry hp) (fun h => Quinary.reaches_prefix h)
    (fun p q => Quinary.reaches_trans p q) (fun i => ⟨_,Quinary.ones_spec i⟩)
    Quinary.s_le_of_lt_pow ?_ hx hy ?_ ?_ hj hit
  · rintro z v ⟨i,t⟩;exact ⟨i,(term5 _ _ _).trans t⟩
  · unfold Quinary.drift;unfold r at a;omega
  unfold r at a;omega

theorem term9 (e x i : Nat) : term 9 e x i=Nonary.iter (Nonary.T e) i x :=
  term_eq (by decide : 2≤9) Nonary.s_zero Nonary.s_eq (f:=Nonary.T e)
    (fun _ => rfl) (fun _ => rfl) (Nonary.iter_succ' _) x i

theorem term4 (e x i : Nat) : term 4 e x i=Quaternary.iter (Quaternary.T e) i x :=
  term_eq (by decide : 2≤4) Quaternary.s_zero Quaternary.s_eq (f:=Quaternary.T e)
    (fun _ => rfl) (fun _ => rfl) (Quaternary.iter_succ' _) x i

theorem base9 (e : Nat) : Universal 9 e := by
  intro x y hx hy
  obtain ⟨i,j,t⟩ := Nonary.driftPair e x y hx hy
  exact ⟨i,j,by rw [term9,term9,t]⟩

theorem base4 (e x y : Nat) (hx : Permitted e x) (hy : Permitted e y) :
    Meet 4 e x y ↔ ((x+e)%3=0 ↔ (y+e)%3=0) := by
  simp only [Meet,term4]
  exact Quaternary.driftStatement e x y hx hy

open PowerFamily
theorem termLarge (a : Nat) (ha : 4≤a) (e x i : Nat) :
    term (2^a+1) e x i=Radix.iter ((radix a ha).T e) i x := by
  let R := radix a ha
  apply term_eq (b:=R.b) R.nontriv R.s_zero R.s_div (f:=R.T e)
    (fun _ => rfl) (fun _ => rfl)
  intro n z
  rw [Radix.iter_add _ n 1]
  rfl

theorem large (a : Nat) (ha : 4≤a) (e : Nat) : Universal (2^a+1) e := by
  intro x y hx hy
  obtain ⟨i,j,t⟩ := PowerFamily.statement a ha e x y hx hy
  exact ⟨i,j,by rw [termLarge a ha,termLarge a ha,t]⟩

end Classification

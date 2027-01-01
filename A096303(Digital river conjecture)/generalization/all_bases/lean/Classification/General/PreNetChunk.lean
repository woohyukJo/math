import Classification.General.PreNetScales

/-! Interval counts, with a translated origin. The translation loss is bounded by the shift even when the two intervals are disjoint. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

noncomputable def chunk (F : Int → Prop) (z : Int) (m : Nat) := count (fun i => F (z+i)) m

variable {F : Int → Prop} {z v : Int}

theorem glue (F : Int → Prop) (z : Int) (m n : Nat) :
    chunk F z (m+n)=chunk F z m+chunk F (z+m) n := by
  unfold chunk
  rw [join]
  simp only [Int.ofNat_add,Int.add_assoc]

theorem cap (F : Int → Prop) (z : Int) (m : Nat) : chunk F z m ≤ m := count_le _ _

theorem shift (F : Int → Prop) (h : (z-v).natAbs ≤ M) (m : Nat) :
    chunk F z m ≤ chunk F v m + M := by
  have swap (a : Int) (d : Nat) : chunk F a d+chunk F (a+d) m =
      chunk F a m + chunk F (a+m) d := by rw [← glue,← glue,Nat.add_comm]
  by_cases dir : z≤v
  · have s := swap z (v-z).toNat
    rw [show z+↑(v-z).toNat=v by omega] at s
    have := cap F z (v-z).toNat
    omega
  have s := swap v (z-v).toNat
  rw [show v+↑(z-v).toNat=z by omega] at s
  have := cap F (v+m) (z-v).toNat
  omega

theorem sum_blocks {P : Nat → Prop} {c a d e : Nat}
    (each : ∀ j<n, c * chunk F (z+↑(j*m)) m + a*m ≤
      d*m + e*count (fun i => P (j*m+i)) m) :
    c*chunk F z (n*m) + a*(n*m) ≤ d*(n*m) + e*count P (n*m) := by
  induction n with
  | zero => simp [chunk,count]
  | succ n ih =>
    have p := Nat.add_le_add (ih (fun j h => each j (by omega))) (each n (Nat.le_refl _))
    rw [Nat.succ_mul,glue,join]
    simp only [Nat.mul_add]
    omega

def holes (F : Int → Prop) (L : Nat) (z : Int) :=
  ¬ ∃ v, F v ∧ (v-z).natAbs ≤ L

theorem no_holes (a : F v) (near : (v-z).natAbs+m ≤ L) :
    chunk (holes F L) z m = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact of_list (xs:=[]) (fun i h g => (g ⟨v,a,by omega⟩).elim)

namespace Model
variable (P : Model b n)

def fraction (F : Int → Prop) (x s k : Nat) :=
  k*s*chunk F (P.Y x) (b^s)+b^s ≤ s*b^s

theorem scaled {a : Nat} (h : 2*w≤s) (p : 0<w)
    (z : 2*(k*w)*a+B ≤ 2*w*B) : k*s*a+B ≤ s*B := by
  rw [Nat.mul_assoc 2 w, Nat.mul_assoc 2, Nat.mul_right_comm k,Nat.mul_comm w B] at z
  have g : k*a≤B := Nat.le_of_mul_le_mul_right (by omega : k*a*w ≤ B*w) p
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have := Nat.mul_le_mul_right d g
  rw [Nat.mul_right_comm k,Nat.mul_comm (2*w+d) B,Nat.mul_add,Nat.mul_add,
    Nat.mul_left_comm _ 2,Nat.mul_left_comm B 2]
  omega

end Model

end Classification.General.PreNearby.Spread

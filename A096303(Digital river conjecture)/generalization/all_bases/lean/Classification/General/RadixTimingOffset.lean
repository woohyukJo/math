import Classification.General.RadixTimingCharge

/-! The largest unit-price offset is the hardest case. Moving back one digit multiplies the available tail by at least the change of the rate. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

open OrderedCharge (Compare)
variable {p s R L K : Nat} {D C g : Int}

theorem tail_split (hz : z.Valid) (le : w≤b) :
    geom z b-before z b w=z.n^w*geom z (b-w) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [before,PreNarrow.join hz w,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem tail_shift (hz : z.Valid) (lt : w<b) :
    z.q*(geom z b-before z b (w+1))≤z.n*(geom z b-before z b w) := by
  rw [tail_split hz lt,tail_split hz (Nat.le_of_lt lt),
    show b-w=b-(w+1)+1 by omega,geom_succ hz,Nat.pow_succ']
  calc
    _ = z.n*(z.n^w*(z.q*geom z (b-(w+1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

def Pays (b : Nat) (z : Weight) (u s : Nat) :=
  z.q^(u-s)*before z b u < z.n^(u-s)*(geom z b-before z b (s+2))

theorem Pays.down (pass : Pays b z u (s+1)) (hz : z.Valid) (short : s+2<b) (le : s+1≤u) :
    Pays b z u s := by
  have prev := Nat.mul_lt_mul_of_pos_left pass hz.qpos
  rw [Pays,show u-s=u-(s+1)+1 by omega,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc]
  refine Nat.lt_of_lt_of_le prev ?_
  rw [show s+1+2=s+2+1 by omega,Nat.mul_left_comm z.q,Nat.mul_comm z.n (z.n^_),
    Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (tail_shift hz short)

theorem Pays.smaller (pass : Pays b z u T) (hz : z.Valid) (room : T+2<b)
    (cap : T≤u) (le : s≤T) : Pays b z u s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact pass
  | succ k ih =>
    apply ih _ (by omega) (by omega)
    exact Pays.down pass hz (by omega) (by omega)

theorem Pays.strict (pass : Pays b z u s) (hz : z.Valid) (budget : u<b)
    (room : s+2<b) (time : v≤u) (entry : w≤s+2) :
    Strict b z (ratio z (u-s)) v w := by
  have clock := Nat.mul_le_mul_left (z.q^(u-s))
    (before_mono hz time (Nat.le_of_lt budget))
  have width := Nat.mul_le_mul_left (z.n^(u-s))
    (before_mono hz entry (Nat.le_of_lt room))
  rw [Pays,Nat.mul_sub] at pass
  change z.q^(u-s)*before z b v+z.n^(u-s)*before z b w<z.n^(u-s)*geom z b
  omega
end Timing

end Classification.General.Radix

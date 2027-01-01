import Classification.General.PreTrackStep

/-! Aligned levels have the form bC at clock C. Their order in
the clock is denoted by d, so the corresponding spatial order is
d+1. The origin uses its given signed order m. -/
namespace Classification.General.PreTrack

def offset (b C : Nat) (x : Nat → Int) (t : Nat) := x (C+t)-↑(b*C:Nat)
def index (b t : Nat) := t/b^(meshExtra b+23)

structure Mission (b g a n m : Nat) (p : Int) (x : Nat → Int) : Prop where
  price : Price b g a
  long : (meshExtra b+25) ≤ n
  normal : ∀ t, t≤b^n → Chart.Normal b a ⟨t,x t⟩ p
  steps : ∀ t, t<b^n → -↑(b^m:Nat)≤x t → PreNext.step b m a t (x t)≤x (t+1)
  miss : ∀ t < b^n, x t < ↑(b^(n+1):Nat)

structure MatchedAt (b m C d : Nat) (x : Nat → Int) : Prop where
  deep : (meshExtra b+23) ≤ d
  div : b^d ∣ C
  origin : C=0 → d+1=m
  near : -1-offset b C x 0 ≤ ↑(radius b (d+1))

variable {b g a n m q C d t i l hi u : Nat} {p : Int} {x : Nat → Int}

theorem MatchedAt.divides (w : MatchedAt b m C d x) : b^(meshExtra b+23) ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow _ w.deep) w.div

private theorem add (hb : 2 ≤ b) (b0 q w j : Nat) (fit : w < b^q) (small : j < b) :
    digits b (b0*b^q+(j*b^q+w))+j =
      digits b (b0+j)+digits b (j*b^q+w) := by
  rw [← Nat.add_assoc,← Nat.add_mul,digits_prefix hb _ _ w fit,
    digits_prefix hb _ _ w fit,digits_small hb j small]
  omega

theorem positive_digits (hb : 2 ≤ b) (div : b^(meshExtra b+23) ∣ C) (small : index b t < b)
    (room : u < (index b t+1)*b^(meshExtra b+24)) :
    digits b u + digits b (C+t) ≤ digits b (b*C+u)+digits b t := by
  obtain ⟨M,eq⟩ := div
  rw [Nat.mul_comm] at eq
  have pos : 0 < b := by omega
  let j := index b t
  have js : j < b := small
  let h := u/b^(meshExtra b+24)
  have low : h ≤ j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos pos)).mpr room)
  have ti : t=j*b^(meshExtra b+23)+t%b^(meshExtra b+23) := by unfold j index; rw [Nat.mul_comm]; exact (Nat.div_add_mod t _).symm
  have ui : u=h*b^(meshExtra b+24)+u%b^(meshExtra b+24) := by rw [Nat.mul_comm]; exact (Nat.div_add_mod u _).symm
  have state := add hb M (meshExtra b+24) (u%b^(meshExtra b+24)) h (Nat.mod_lt _ (Nat.pow_pos pos)) (by omega)
  have clock := add hb M (meshExtra b+23) (t%b^(meshExtra b+23)) j (Nat.mod_lt _ (Nat.pow_pos pos)) small
  rw [← ui] at state
  rw [← ti] at clock
  have bound := digits_add_le b (M+h) (j-h)
  rw [show M+h+(j-h)=M+j by omega,digits_small hb (j-h) (Nat.lt_of_le_of_lt (Nat.sub_le j h) js)] at bound
  rw [eq,Nat.mul_left_comm b M,← Nat.pow_succ' (n:=(meshExtra b+23))]
  change digits b u+digits b (M*b^(meshExtra b+23)+t) ≤ digits b (M*b^(meshExtra b+24)+u)+digits b t
  omega

theorem negative_digits (hb : 2 ≤ b) (div : b^d ∣ C) (pos : 0 < C)
    (small : u < b^(d+1)) (t : Nat) :
    digits b (C+t)+(b-1)*(d+1) ≤
    digits b (b*C-1-u)+digits b u+1+digits b t := by
  obtain ⟨M,eq⟩ := div
  rw [Nat.mul_comm] at eq
  have positive : 0 < M := Nat.pos_of_mul_pos_right (by rwa [← eq] : 0 < M*b^d)
  have left := digits_before_boundary hb positive _ _ small
  have right := digits_add_le b C t
  have lead := digits_shift hb M d
  have one := digits_add_le b (M-1) 1
  rw [Nat.sub_add_cancel positive,digits_small hb 1 (by omega)] at one
  rw [eq] at right
  rw [eq,Nat.mul_left_comm b M,← Nat.pow_succ' (n:=d)]
  change digits b (M*b^d+t)+(b-1)*(d+1) ≤
    digits b (M*b^(d+1)-1-u)+digits b u+1+digits b t
  omega

namespace Mission
variable (run : Mission b g a n m p x)
include run

theorem phase (le : C+t ≤ b^n) :
    Chart.Normal b a ⟨t,offset b C x t⟩ ((2:Int)^C*p) := by
  have hb := run.price.hb
  have norm := run.normal (C+t) le
  unfold Chart.Normal at norm ⊢
  dsimp only at norm ⊢
  rw [← Int.mul_assoc,← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,
    ← Int.ofNat_mul,← Nat.pow_add,Nat.add_comm t C,Int.natCast_pow,Int.ofNat_two,← norm]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-↑C,?_⟩
  rw [Int.mul_neg,← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left C (by omega : 0 < b)
  simp only [Chart.phase,offset]
  omega

theorem follow (w : MatchedAt b m C d x) (short : 2*l+2 ≤ b)
    (endtime : C+hi ≤ b^n) (length : hi ≤ l*b^(meshExtra b+23))
    (clear : ∀ t < hi, offset b C x t < ↑((index b t+1)*b^(meshExtra b+24):Nat)) :
    Follow b g a (d+1) l hi ((2:Int)^C*p) (offset b C x) := by
  have hb := run.price.hb
  refine ⟨run.price,by have := w.deep; omega,short,length,w.near,
    fun t le => run.phase (by omega),?_,?_⟩
  · intro t lt pos
    have room := clear t lt
    have count : index b t < l := (Nat.div_lt_iff_lt_mul
      (Nat.pow_pos (by omega : 0 < b))).mpr (by omega)
    have digit := positive_digits (u:=(offset b C x t).toNat) hb w.divides
      (by omega : index b t < b) (by
        have := Nat.mul_pos (Nat.succ_pos (index b t)) (Nat.pow_pos (n:=(meshExtra b+24)) (by omega : 0 < b))
        omega)
    have alive : 0 ≤ x (C+t) := by unfold offset at pos; omega
    have step := run.steps (C+t) (by omega) (by omega)
    rw [PreNext.step,if_pos alive] at step
    rw [show b*C+(offset b C x t).toNat=(x (C+t)).toNat by unfold offset at *; omega] at digit
    unfold Chart.positive at *
    unfold offset at *
    rw [← Nat.add_assoc]
    omega
  intro t lt neg small
  by_cases zero : C=0
  · have order := w.origin zero
    subst C
    simp only [offset,Nat.zero_add,Nat.mul_zero,Int.ofNat_zero,Int.sub_zero] at *
    have step := run.steps t (by omega) (by rw [← order];omega)
    rw [PreNext.step,if_neg (by omega),← order] at step
    exact step
  have high : b^(d+1) ≤ b*C := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) w.div)
  have digit := negative_digits hb w.div (by omega) small t
  unfold offset at *
  rw [show b*C-1-(-1-(x (C+t)-↑(b*C:Nat))).toNat=(x (C+t)).toNat by omega] at digit
  have step := run.steps (C+t) (by omega) (by omega)
  rw [PreNext.step,if_pos (by omega),Chart.positive] at step
  rw [← Nat.add_assoc]
  omega

end Mission
end Classification.General.PreTrack

import Classification.General.PreFourthShort

/-!
The inner signed comparison of LastReset §2, with the four prices
g+3, g+2, g+1, g. Only the final h² inputs are prescribed.
-/
namespace Classification.General.PreResetInner

def Scale (b l h L : Nat) : Prop :=
  PreShort.Window b l L ∧ L+(b-1)*h = (b-1)*l+(b-9)+PreShort.pivot b l

def coeff (b g d : Nat) : Int := (g : Int)-d+1-↑(b-1 : Nat)

def step (b h : Nat) (A : Int) (t : Nat) (z : Int) : Int :=
  if 0 ≤ z then Chart.positive b A t z.toNat
  else z+↑((b-1)*h : Nat)-1-↑(digits b (-1-z).toNat)+A-↑(digits b t)

structure Trace (b h g d M : Nat) (allow : Int → Prop) (z : Nat → Int) : Prop where
  lower : ∀ t, b^(h-1)-h*h ≤ t → t < b^(h-1) →
    -↑((b-1)*h : Nat)-↑(h/1000 : Nat) ≤ z t
  upper : ∀ t, b^(h-1)-h*h ≤ t → t < b^(h-1) → z t ≤ ↑(M*h : Nat)
  move : ∀ t, b^(h-1)-h*h ≤ t → t < b^(h-1) →
    z (t+1) = step b h (coeff b g d) t (z t)
  phase : ∃ p, allow p ∧ ∀ t, b^(h-1)-h*h ≤ t → t < b^(h-1) →
    Chart.Normal b (coeff b g d) ⟨t,z t⟩ p

/-- The digit sum is κ+2+d. Its last digit 3 permits four consecutive
clock prefixes without a borrow in that digit. -/
def v (b d : Nat) := b*(b*d+(b-10))+3
def head (b l h d j : Nat) := b^(h-1-l)-1-(v b d-j)
def clock (b l h d j : Nat) := head b l h d j*b^l
def word (b l h d j : Nat) (z : Nat → Int) (t : Nat) :=
  (↑(PreShort.pivot b l)+z (clock b l h d j+t)).toNat

variable {b l h g d M L j t : Nat} {allow : Int → Prop} {z : Nat → Int}

theorem v_size (hb : 128 ≤ b) (hd : d+4 ≤ 3*b/5) : 4 ≤ v b d ∧ v b d+1 ≤ b^3 := by
  have room := Nat.mul_le_mul_left b (by omega : d+1 ≤ b)
  rw [Nat.mul_succ,← Nat.pow_two b] at room
  have big := Nat.mul_le_mul_left b (by omega : 1 ≤ b*d+(b-10))
  rw [Nat.mul_one] at big
  have fit := Nat.mul_le_mul_left b (by omega : b*d+(b-10)+1 ≤ b^2)
  rw [Nat.mul_succ,show b*b^2=b^3 from Nat.pow_succ'.symm] at fit
  unfold v
  omega

theorem v_digits (hb : 128 ≤ b) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3) :
    digits b (v b d-j) = (b-9)+2+d-j := by
  have hb' : 2 ≤ b := by omega
  rw [v,Nat.add_sub_assoc hj,digits_digit hb' _ _ (by omega),
    digits_digit hb' _ _ (by omega),digits_small hb' d (by omega)]
  omega

/-- Exact complement at a simple target. The deficit can span many
whole cells, unlike the usual one-cell complement formula. -/
theorem complement {a x : Nat} (hb : 2 ≤ b) (ha : a < b) (hx : x < a*b^l) :
    digits b (a*b^l-1-x)+digits b x = a-1+(b-1)*l := by
  have pos := Nat.pow_pos (by omega : 0 < b) (n := l)
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr hx
  have rem := Nat.mod_lt x pos
  have qpos := Nat.zero_le (x/b^l)
  have rpos := Nat.zero_le (x%b^l)
  have eq : x/b^l*b^l+x%b^l=x := by rw [Nat.mul_comm, Nat.div_add_mod]
  have A : (a-1-x/b^l)*b^l + x/b^l*b^l + b^l = a*b^l := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-x/b^l+x/b^l).succ=a by omega]
  have first := digits_prefix hb (x/b^l) l _ rem
  rw [eq,digits_small hb (x/b^l) (by omega)] at first
  have last := digits_complement hb l (x%b^l) rem
  rw [show a*b^l-1-x=(a-1-x/b^l)*b^l+(b^l-1-x%b^l) by omega,
    digits_prefix hb _ _ _ (by omega),digits_small hb (a-1-x/b^l) (by omega)]
  omega

end Classification.General.PreResetInner

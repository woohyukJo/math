import Quinary.Reduction

namespace Quinary

theorem small (n : Nat) (hn : n < 5) : s n = n := by
  simpa [s_zero] using s_digit 0 n hn

theorem block (j k x : Nat) (hx : x < 5^k) :
    s ((j+1)*5^k-1-x) + s x = s j + 4*k := by
  rw [Nat.succ_mul, show j*5^k+5^k-1-x = j*5^k+(5^k-1-x) by omega,
      s_prefix j k _ (by omega)]
  have := s_compl k x hx
  omega

theorem decompose (k x : Nat) (hx : x < 4*5^k) :
    ∃ j i, j < 4 ∧ i < 5^k ∧ x=j*5^k+i := by
  have p := Nat.pow_pos (by decide : 0<5) (n := k)
  exact ⟨x/5^k,x%5^k,(Nat.div_lt_iff_lt_mul p).mpr hx,Nat.mod_lt _ p,
    by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem prefixSum (j : Nat) (hj : j < 4) : s (8-j) + j = 4 := by
  have b := s_digit 1 (3-j) (by omega)
  rw [show 5*1+(3-j)=8-j by omega,small 1 (by decide)] at b
  omega

theorem doubleBlock (k x : Nat) (hx : x < 4*5^k) :
    s (4*5^k-1-x)+s x=4*k+3 ∧ s (5*5^k-1-x)+s x=4*k+4 ∧
    s (9*5^k-1-x)+s x=4*k+4 := by
  obtain ⟨j,i,hj,hi,rfl⟩ := decompose k x hx
  have u : j*5^k ≤ 3*5^k := Nat.mul_le_mul_right _ (by omega)
  have shift (d : Nat) (hd : 3 ≤ d) :
      s ((d+1)*5^k-1-(j*5^k+i))+s (j*5^k+i)=s (d-j)+j+4*k := by
    have := Nat.mul_le_mul_right (5^k) (show j ≤ d by omega)
    have a := block (d-j) k i hi
    rw [show (d-j+1)*5^k-1-i=(d+1)*5^k-1-(j*5^k+i) by
      rw [Nat.succ_mul,Nat.sub_mul,Nat.succ_mul];omega] at a
    rw [s_prefix j k i hi,small j (by omega)]
    omega
  have a := shift 3 (by decide)
  have b := shift 4 (by decide)
  have c := shift 8 (by decide)
  rw [small (3-j) (by omega)] at a
  rw [small (4-j) (by omega)] at b
  rw [prefixSum j hj] at c
  simp only [Nat.reduceAdd] at a b c
  omega

theorem translated (k x d : Nat) (hd : d+x/5^k < 5) :
    s (d*5^k+x)=d+s x := by
  have h := Nat.mod_lt x (Nat.pow_pos (by decide : 0<5) (n := k))
  have a := s_prefix (x/5^k) k _ h
  have b := s_prefix (d+x/5^k) k _ h
  rw [Nat.mul_comm,Nat.div_add_mod,small (x/5^k) (by omega)] at a
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (x/5^k),Nat.div_add_mod,small _ hd] at b
  omega

def U (K : Nat) := 5^(K/8)
def W (K : Nat) := 5^(K/18)
def Within (K : Nat) (y : Int) := -(W K : Int) ≤ y ∧ y ≤ W K

/-- Index i denotes t-1 in the paper. -/
def update (K e i : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + s y.toNat - s i
  else y + K - s (-1-y).toNat - s (i+e)

/-- From time a+n down to a. -/
def run (K e a : Nat) : Nat → Int → Int
  | 0, y => y
  | n+1, y => run K e a n (update K e (a+n) y)

theorem splitRun (K e a n m : Nat) (y : Int) :
    run K e a (n+m) y = run K e a n (run K e (a+n) m y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, run, ih, run, Nat.add_assoc]

def Collapse (K e : Nat) := ∃ v, ∀ y, Within K y → run K e 0 (U K) y = v

/-- The translated update at t = 4P/5 + i + 1. -/
theorem exactStep (K e k i : Nat) (hk : 1 ≤ k) (hi : i < 5^(k-1))
    (z : Int) (hl : -(5^k : Nat) ≤ z) (hu : z < (5^k : Nat)) :
    update K e (4*5^(k-1)+i) ((4*5^k : Nat)+z) =
      (4*5^k : Nat) + update (4*k-1) 0 i z := by
  have h := s_prefix 4 (k-1) i hi
  rw [small 4 (by decide)] at h
  unfold update
  rw [if_pos (by omega : 0 ≤ (4*5^k : Nat)+z)]
  split
  · have b := s_prefix 4 k z.toNat (by omega)
    rw [small 4 (by decide)] at b
    rw [show ((4*5^k : Nat)+z).toNat = 4*5^k+z.toNat by omega,b,h]
    omega
  · have b := (doubleBlock k (-1-z).toNat (by omega)).1
    rw [show ((4*5^k : Nat)+z).toNat = 4*5^k-1-(-1-z).toNat by omega,h, Nat.add_zero]
    omega

end Quinary

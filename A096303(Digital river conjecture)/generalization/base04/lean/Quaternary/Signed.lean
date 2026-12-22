import Quaternary.Reduction

namespace Quaternary

theorem small (n : Nat) (hn : n < 4) : s n = n := by
  simpa [s_zero] using s_digit 0 n hn

theorem block (j k x : Nat) (hx : x < 4^k) :
    s ((j+1)*4^k-1-x) + s x = s j + 3*k := by
  rw [Nat.succ_mul, show j*4^k+4^k-1-x = j*4^k+(4^k-1-x) by omega,
      s_prefix j k _ (by omega)]
  have := s_compl k x hx
  omega

theorem decompose (k x : Nat) (hx : x < 3*4^k) :
    ∃ j i, j < 3 ∧ i < 4^k ∧ x=j*4^k+i := by
  have p := Nat.pow_pos (by decide : 0<4) (n := k)
  exact ⟨x/4^k,x%4^k,(Nat.div_lt_iff_lt_mul p).mpr hx,Nat.mod_lt _ p,
    by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem prefixSum (j : Nat) (hj : j < 3) : s (6-j) + j = 3 := by
  have b := s_digit 1 (2-j) (by omega)
  rw [show 4*1+(2-j)=6-j by omega,small 1 (by decide)] at b
  omega

theorem doubleBlock (k x : Nat) (hx : x < 3*4^k) :
    s (3*4^k-1-x)+s x=3*k+2 ∧ s (4*4^k-1-x)+s x=3*k+3 ∧
    s (7*4^k-1-x)+s x=3*k+3 := by
  obtain ⟨j,i,hj,hi,rfl⟩ := decompose k x hx
  have u : j*4^k ≤ 3*4^k := Nat.mul_le_mul_right _ (by omega)
  have shift (d : Nat) (hd : 2 ≤ d) :
      s ((d+1)*4^k-1-(j*4^k+i))+s (j*4^k+i)=s (d-j)+j+3*k := by
    have := Nat.mul_le_mul_right (4^k) (show j ≤ d by omega)
    have a := block (d-j) k i hi
    rw [show (d-j+1)*4^k-1-i=(d+1)*4^k-1-(j*4^k+i) by
      rw [Nat.succ_mul,Nat.sub_mul,Nat.succ_mul];omega] at a
    rw [s_prefix j k i hi,small j (by omega)]
    omega
  have a := shift 2 (by decide)
  have b := shift 3 (by decide)
  have c := shift 6 (by decide)
  rw [small (2-j) (by omega)] at a
  rw [small (3-j) (by omega)] at b
  rw [prefixSum j hj] at c
  simp only [Nat.reduceAdd] at a b c
  omega

theorem translated (k x d : Nat) (hd : d+x/4^k < 4) :
    s (d*4^k+x)=d+s x := by
  have h := Nat.mod_lt x (Nat.pow_pos (by decide : 0<4) (n := k))
  have a := s_prefix (x/4^k) k _ h
  have b := s_prefix (d+x/4^k) k _ h
  rw [Nat.mul_comm,Nat.div_add_mod,small (x/4^k) (by omega)] at a
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (x/4^k),Nat.div_add_mod,small _ hd] at b
  omega

def U (K : Nat) := 4^(K/6)
def W (K : Nat) := 4^(2*K/27)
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

def Collapse (K e : Nat) := ∃ v : Nat → Int, ∀ y, Within K y → ∃ i < 3, run K e 0 (U K) y = v i

/-- The translated update at t = 3P/4 + i + 1. -/
theorem exactStep (K e k i : Nat) (hk : 1 ≤ k) (hi : i < 4^(k-1))
    (z : Int) (hl : -(4^k : Nat) ≤ z) (hu : z < (4^k : Nat)) :
    update K e (3*4^(k-1)+i) ((3*4^k : Nat)+z) =
      (3*4^k : Nat) + update (3*k-1) 0 i z := by
  have h := s_prefix 3 (k-1) i hi
  rw [small 3 (by decide)] at h
  unfold update
  rw [if_pos (by omega : 0 ≤ (3*4^k : Nat)+z)]
  split
  · have b := s_prefix 3 k z.toNat (by omega)
    rw [small 3 (by decide)] at b
    rw [show ((3*4^k : Nat)+z).toNat = 3*4^k+z.toNat by omega,b,h]
    omega
  · have b := (doubleBlock k (-1-z).toNat (by omega)).1
    rw [show ((3*4^k : Nat)+z).toNat = 3*4^k-1-(-1-z).toNat by omega,h, Nat.add_zero]
    omega

end Quaternary

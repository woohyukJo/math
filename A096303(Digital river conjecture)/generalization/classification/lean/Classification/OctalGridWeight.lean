import Classification.OctalInterval
namespace Classification.Octal.Grid
open Cell
variable {n p k x i j : Nat}

theorem splitPrice (hp : p<8^n) (hx : x<8^k) :
    wt (n+k) (p*8^k+x)=wt n p*wt k x := by
  have e : O.s (p*8^k+x)=O.s p+O.s x := O.prefixSum _ _ _ hx
  have a : O.s p≤7*n := O.lowDigits n _ hp
  have b : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price
  rw [e,show 7*(n+k)-(O.s p+O.s x)=7*n-O.s p+(7*k-O.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightWord (hp : p<8^n) (hx : x≤8^k) :
    span (wt (n+k)) (p*8^k) (p*8^k+x)=wt n p*total (wt k) x := by
  have e := shift (wt (n+k)) (p*8^k) 0 x
  simp only [Nat.add_zero,span,total,Nat.sub_zero] at e
  unfold span
  rw [e]
  exact constantScale (fun _ t => splitPrice hp (Nat.lt_of_lt_of_le t hx))

theorem weightScale (k : Nat) (hi : i≤8^n) :
    total (wt (n+k)) (i*8^k)=total (wt n) i*radixSum^k := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have t := weightWord (k:=k) (show i<8^n from hi) (Nat.le_refl _)
    rw [whole,span] at t
    have := extendTotal (wt (n+k)) (Nat.le_add_right (i*8^k) (8^k))
    rw [Nat.succ_mul,total,Nat.add_mul,← ih (by omega)]
    omega

theorem spanScale (k : Nat) (l : i≤j) (hi : j≤8^n) :
    span (wt (n+k)) (i*8^k) (j*8^k)=span (wt n) i j*radixSum^k := by
  rw [span,weightScale k (Nat.le_trans l hi),weightScale k hi,← Nat.sub_mul,span]

theorem extraWeight (hk : 12≤k) (hp : p<8^5) :
    span (wt (5+k)) (p*8^k) (p*8^k+8^(k-12))≤den^17*radixSum^(k-12) := by
  rw [weightWord hp (show 8^(k-12)≤8^k from O.pow_mono (Nat.sub_le k 12))]
  have eq := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le hk] at eq
  rw [eq,show 17=5+12 from rfl,Nat.pow_add den, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (most hp)

/-- Exact evaluation by five octal digits avoids reducing a sum
    with tens of thousands of summands in each numerical test. -/
def quick : Nat → Nat → Nat
  | 0,n => if n=0 then 0 else 1
  | k+1,n =>
    let d := n/8^k
    total factor d*radixSum^k + factor d*quick k (n%8^k)

theorem quickCorrect (hi : x≤8^k) : quick k x=total (wt k) x := by
  induction k generalizing x with
  | zero =>
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · rfl
    exact (whole 0).symm
  | succ k ih =>
    let d := x/8^k
    let r := x%8^k
    have pos : 0<8^k := O.pow_pos _
    have lim : r<8^k := Nat.mod_lt _ pos
    have e : d*8^k+r=x := by unfold d r;rw [Nat.mul_comm,Nat.div_add_mod]
    have small : d≤8 := by
      by_cases lt : d≤8
      · exact lt
      have b := Nat.mul_le_mul_right (8^k) (show 9≤d by omega)
      rw [Nat.pow_succ] at hi
      omega
    have part (t : Nat) (h : t≤8) :
        total (wt (k+1)) (t*8^k)=total factor t*radixSum^k := by
      induction t with
      | zero => simp [total]
      | succ t it =>
        rw [Nat.succ_mul,totalSplit h (Nat.le_refl _),it (by omega),whole,
          total,Nat.add_mul]
    rw [quick]
    change total factor d*_+factor d*quick k r=_
    rw [ih (Nat.le_of_lt lim)]
    by_cases lt : d<8
    · conv => rhs;arg 2;rw [← e]
      rw [totalSplit lt (Nat.le_of_lt lim),part d small]
    have z : r=0 := by
      have := (show x≤8*8^k by rw [← Nat.pow_succ'];exact hi)
      rw [show d=8 by omega] at e;omega
    rw [z,Nat.add_zero] at e
    rw [z,total,Nat.mul_zero,Nat.add_zero,← part d small,e]

end Classification.Octal.Grid

import Nonary.Gap
namespace Nonary

theorem dropEnd {v : Nat → Int} {B j : Nat} (p : Lagging B v) (hj : 10 ≤ j)
    (hi : 9^(j+1) ≤ B) (start : v (9^(j+1)-1024) ≤ (pivot:Int)+843) :
    v (9^(j+1)) ≤ (pivot:Int)-8501 := by
  let Q := 9^(j+1)
  have big : 9^10 ≤ Q := powMono (by omega)
  let y := fun i => if v (Q-i)<0 then 19999+(i:Int) else (pivot:Int)-1-v (Q-i)
  have move (i : Nat) (l : i<1024) (low : -844 ≤ y (i+1)) :
      (y (i+1)+844).toNat%8=(i+844)%8 ∧
      (20000 ≤ y i+844 ∨
       (lowerValue (y (i+1)+844).toNat : Int) ≤ y i + 844 + s i) := by
    let t := Q-(i+1)
    have e : Q-i=t+1 := by unfold t;omega
    have ht : t<B := by unfold t;change Q ≤ B at hi;omega
    unfold y at *
    rw [e]
    by_cases neg : v t<0
    · have u := p.restart _ ht neg
      change v (Q-(i+1)) < 0 at neg
      rw [if_pos neg]
      refine ⟨by omega,Or.inl ?_⟩
      unfold pivot
      split <;> omega
    change ¬v (Q-(i+1))<0 at neg
    rw [if_neg neg] at low ⊢
    change ¬v t<0 at neg
    have b := p.step t ht (by omega)
    have d := s_compl (j+1) i (by change _<Q;omega)
    rw [show 9^(j+1)-1-i=t by change Q-1-i=t;unfold t;omega] at d
    have al := p.aligned t (by omega) (by omega)
    change ¬v t<0 at neg
    change -844 ≤ (pivot:Int)-1-v t at low
    constructor
    · obtain ⟨a,e'⟩ := al
      have h : Q%8=1 := powMod _
      change (((pivot:Int)-1-v t)+844).toNat%8=(i+844)%8
      unfold t pivot at *
      omega
    by_cases exit : v (t+1)<0
    · rw [if_pos exit];omega
    rw [if_neg exit]
    apply Or.inr
    change (lowerValue (((pivot:Int)-1-v t)+844).toNat : Int) ≤ _
    let x := (((pivot:Int)-1-v t)+844).toNat
    change (lowerValue x:Int) ≤ _
    unfold lowerValue
    simp only [Base.ds_eq]
    split
    next sm =>
      have hz : 843-x < 9^10 := by omega
      have a := s_prefix 1 10 _ hz
      rw [Nat.one_mul,small 1 (by decide)] at a
      rw [show 9^10+(843-x)=(v t).toNat by unfold x pivot at *;omega] at a
      have u := s_le_of_lt_pow 4 (843-x) (by omega)
      unfold F at b
      unfold x pivot at *
      omega
    next large =>
      have a := s_compl 10 (x-844) (by unfold x pivot at *;omega)
      rw [show 9^10-1-(x-844)=(v t).toNat by unfold x pivot at *;omega] at a
      unfold F at b
      unfold x pivot at *
      omega
  have b := dropGap y (by unfold y Q;split <;> omega) move
  unfold y Q at b
  rw [Nat.sub_zero] at b
  unfold pivot at *
  split at b <;> omega

theorem across {v : Nat → Int} {B j : Nat} (p : Lagging B v) (hj : 10 ≤ j)
    (u : v (9^j) ≤ (pivot:Int)-8501) (d : Nat) (hd : 1 ≤ d) (h : d≤8)
    (endpt : (d+1)*9^j ≤ B) :
    (∀ i ≤ 9^j, v (d*9^j+i) ≤ (pivot:Int)+843) ∧ v ((d+1)*9^j) ≤ (pivot:Int)+192 := by
  induction hd with
  | refl => exact gapBlock p hj 1 (by decide) h endpt (by simpa using u)
  | @step d hd ih =>
    rw [Nat.succ_mul (d+1)] at endpt
    have := grows j
    change 1 ≤ d at hd
    exact gapBlock p hj (d+1) (by omega) h (by rw [Nat.succ_mul (d+1)];omega)
      (by rw [if_neg (by omega : d+1≠1)];exact (ih (by omega) (by omega)).2)

theorem persistent {B : Nat} {v : Nat → Int} (p : Lagging B v) (j : Nat)
    (hj : 10 ≤ j) (hu : 9^j ≤ B) : v (9^j) ≤ (pivot:Int)-8501 := by
  induction hj with
  | refl => exact lagStart p hu
  | @step j hj ih =>
    change 10 ≤ j at hj
    have e : 9^(j+1) = (8+1)*9^j := by rw [Nat.pow_succ,Nat.mul_comm]
    have b := across p hj (ih (by omega)) 8 (by decide) (by decide) (by rwa [← e])
    apply dropEnd p hj hu
    have q := powMono hj
    have l := b.1 (9^j-1024) (by omega)
    rw [show 8*9^j+(9^j-1024)=9^(j+1)-1024 by omega] at l
    exact l

theorem bounded {k B : Nat} (hk : 10 ≤ k) (e : B=8*9^k) {v : Nat → Int}
    (p : Lagging B v) : v B ≤ (pivot:Int)+192 := by
  have u := persistent p k hk (by omega)
  have q := (across p hk u 7 (by decide) (by decide) (by omega)).2
  rwa [e]
end Nonary

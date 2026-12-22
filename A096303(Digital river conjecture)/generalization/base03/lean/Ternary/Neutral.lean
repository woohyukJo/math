import Ternary.Translate
namespace Ternary

theorem lastTwo {h H U J : Nat} (hh : 1094 ≤ h) (z : Size h H U J)
    {v : Nat → Nat} (n : Neutral v (3^h)) :
    4*v (3^h) ≤ 3*3^h := by
  let Q := 3^(h-1)
  have e : 3^h=3*Q := by unfold Q; rw [Nat.mul_comm,← Nat.pow_succ,show (h-1).succ=h by omega]
  have d : Q=3*3^(h-2) := by unfold Q; rw [Nat.mul_comm,← Nat.pow_succ,show (h-2).succ=h-1 by omega]
  have vq : 10*v Q ≤ 19*Q := by
    rw [d]
    exact translateFirst (by omega) (by rw [show 9*3^(h-2)=3^h by omega]; exact n)
  have large := z.delay
  change 32*(2*h+3)*(J+2) < Q at large
  rw [Nat.mul_assoc,Nat.mul_add] at large
  have jsmall : J < Q := by
    have := Nat.le_mul_of_pos_left J (by omega : 0 < 2*h+3)
    omega
  have early (j : Nat) (hj : j ≤ J) : 10*v (Q+j) ≤ 19*Q+10*((2*h+3)*j) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have a := n.2 (Q+j) (by omega)
      have b := s_le_of_lt_pow h _ (n.1 (Q+j) (by omega))
      rw [← Nat.add_assoc,Nat.mul_succ]
      have := ih (by omega)
      unfold F at a
      omega
  have step (i : Nat) (hi : i < 3^h) (hv : 2*Q ≤ v i) :
      v (i+1)+s i = 2*Q+2+F (v i-2*Q) := by
    have b := n.1 i (by omega)
    have a := s_prefix 2 (h-1) (v i-2*Q) (by change _ < Q; omega)
    change s (2*Q+(v i-2*Q)) = _ at a
    rw [show 2*Q+(v i-2*Q)=v i by omega,small 2 (by decide)] at a
    have := n.2 i hi
    unfold F at *
    omega
  have low (i : Nat) (hi : i < 3^h) (hv : v i < 2*Q) : v (i+1) ≤ 2*Q+2*h := by
    have a := n.2 i hi
    have b := s_le_of_lt_pow h _ (n.1 i (by omega))
    unfold F at *
    omega
  obtain ⟨f,hf⟩ := z.late
  have b := z.floor
  have middle (j : Nat) (hj : J ≤ j) (hu : j ≤ Q) : v (Q+j) ≤ 2*Q+f j := by
    induction hj with
    | refl => have := early J (by omega); omega
    | @step j hj ih =>
      change J ≤ j at hj
      change v (Q+j+1) ≤ 2*Q+f (j+1)
      have l := hf (j+1) (by omega)
      have t := ih (by omega)
      by_cases h1 : v (Q+j)<2*Q
      · have := low (Q+j) (by omega) h1; omega
      have a := step (Q+j) (by omega) (by omega)
      have u := (hf j hj).2.2 (v (Q+j)-2*Q) (by omega)
      have c := translated (h-1) j (by change j<2*Q; omega)
      change s (Q+j)=1+s j at c
      omega
  have mv : v (2*Q) ≤ 2*Q+U := by
    have m := middle Q (by omega) (by omega)
    rw [show Q+Q=2*Q by omega] at m
    have := (hf Q (by omega)).2.1
    omega
  obtain ⟨A,V,⟨g,hg⟩,floor,_,_,_,hw⟩ := window h hh
  have peak := z.peak
  have final (j : Nat) (hj : j ≤ Q) : v (2*Q+j) ≤ 2*Q+g j := by
    induction j with
    | zero => rw [Nat.add_zero]; have := (hg 0).1; omega
    | succ j ih =>
      rw [← Nat.add_assoc]
      have l := hg (j+1)
      have t := ih (by omega)
      by_cases h1 : v (2*Q+j)<2*Q
      · have := low (2*Q+j) (by omega) h1; omega
      have a := step (2*Q+j) (by omega) (by omega)
      have u := (hg j).2.2 (v (2*Q+j)-2*Q) (by omega)
      have c := s_prefix 2 (h-1) j hj
      rw [small 2 (by decide)] at c
      change s (2*Q+j)=2+s j at c
      omega
  have scale : 3^((2*h)/10+2) ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at scale
  unfold W at hw
  have l := final Q (by omega)
  rw [show 2*Q+Q=3^h by omega] at l
  have := (hg Q).2.1
  omega
end Ternary

import Nonary.Translate
namespace Nonary

theorem neutralBlock {h H U J Q : Nat} (hh : 800 ≤ h) (z : Size h H U J)
    (eq : Q=9^(h-1)) (power : 9^h=9*Q) {v : Nat → Nat} (n : Neutral v (9^h))
    {b c a d : Nat} (hd : d ≤ 8) (hb : b ≤ 1) (cost : d+b=2+c)
    (clock : Orbit H U b c a) (ha : a ≤ Q) (start : v (d*Q+a) ≤ 8*Q+H) :
    v ((d+1)*Q) ≤ 8*Q+H := by
  obtain ⟨f,hf⟩ := clock
  have big := linear h (by omega)
  have floor := z.floor
  obtain ⟨p,hp,pe⟩ := z.period
  have up : U < Q := by have := z.small; omega
  have q0 : Q>0 := by omega
  have pos : 1 ≤ p := by
    have b := (hf a (by omega)).2.1 H ((hf a (by omega)).1 _ (by omega))
    by_cases w : p=0
    · rw [w,Nat.pow_zero] at hp
      omega
    omega
  let w := fun i => v (d*Q+i)-8*Q
  have bound (i : Nat) (lo : a ≤ i) (hi : i ≤ Q) : f i (w i) ∧ w i ≤ H+(Q-i) := by
    induction lo with
    | refl =>
      have l : w a ≤ H := by unfold w; omega
      exact ⟨(hf a (by omega)).1 _ l,by omega⟩
    | @step i lo ih =>
      change a ≤ i at lo
      obtain ⟨mem,m⟩ := ih (by omega)
      have l := hf i lo
      have r := hf (i+1) (by omega)
      have u := l.2.1 _ mem
      have lt : d*Q+i < 9^h := by have := Nat.mul_le_mul_right Q hd;omega
      have t := n.2 _ lt
      have next : w (i+1) ≤ H ∨ w (i+1)=F (w i)+b-(s i+c) := by
        by_cases sm : v (d*Q+i)<8*Q
        · have a1 := s_le_of_lt_pow h _ (n.1 _ (Nat.le_of_lt lt))
          unfold F at t
          apply Or.inl
          unfold w
          rw [← Nat.add_assoc]
          omega
        have a1 := s_prefix d (h-1) i (by omega)
        rw [← eq,small d (by omega)] at a1
        have a2 := s_prefix 8 (h-1) (w i) (by omega)
        rw [← eq,show 8*Q+w i=v (d*Q+i) by unfold w;omega,small 8 (by decide)] at a2
        apply Or.inr
        unfold F w at *
        rw [← Nat.add_assoc]
        omega
      rw [Nat.succ_eq_add_one]
      rcases next with inject|e
      · exact ⟨r.1 _ inject,by omega⟩
      have nxt : f (i+1) (w (i+1)) := by rw [e];exact l.2.2 _ mem
      refine ⟨nxt,?_⟩
      have v1 := r.2.1 _ nxt
      by_cases late : Q-1-i ≤ U
      · have a1 := ds_le pos (Nat.le_trans u (Nat.le_of_eq hp))
        have a2 := ds_le pos (Nat.le_trans late (Nat.le_of_eq hp))
        have a3 := s_compl (h-1) i (by omega)
        rw [← eq] at a3
        unfold F at e
        omega
      omega
  have m := (bound Q ha (by omega)).2
  unfold w at m
  rw [Nat.succ_mul]
  omega

theorem lastEight {h H U J : Nat} (hh : 800 ≤ h) (z : Size h H U J)
    {v : Nat → Nat} (n : Neutral v (9^h)) :
    10*v (9^h) ≤ 9*9^h := by
  let Q := 9^(h-1)
  have e : 9^h=9*Q := by unfold Q; rw [Nat.mul_comm,← Nat.pow_succ,show (h-1).succ=h by omega]
  have d : Q=9*9^(h-2) := by unfold Q; rw [Nat.mul_comm,← Nat.pow_succ,show (h-2).succ=h-1 by omega]
  have vq : 162*v Q ≤ 1295*Q := by
    rw [d]
    exact translateFirst (by omega) (by rw [show 81*9^(h-2)=9^h by omega]; exact n)
  have large := z.delay
  change 512*(8*h+9)*(J+302) < Q at large
  rw [Nat.mul_assoc,Nat.mul_add] at large
  have jsmall : J < Q := by
    have := Nat.le_mul_of_pos_left J (by omega : 0 < 8*h+9)
    omega
  have early (j : Nat) (hj : j ≤ J) : 162*v (Q+j) ≤ 1295*Q+162*((8*h+9)*j) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have a := n.2 (Q+j) (by omega)
      have b := s_le_of_lt_pow h _ (n.1 (Q+j) (by omega))
      rw [← Nat.add_assoc,Nat.mul_succ]
      have := ih (by omega)
      unfold F at a
      omega
  have b1 := neutralBlock (Q := Q) hh z rfl e n (d := 1) (by decide) (by decide) (by decide)
    z.late (by omega) (by rw [Nat.one_mul];have := early J (by omega);omega)
  have b2 := neutralBlock (Q := Q) hh z rfl e n (d := 2) (by decide) (by decide) (by decide)
    (z.forward 0) (by omega) b1
  have b3 := neutralBlock (Q := Q) hh z rfl e n (d := 3) (by decide) (by decide) (by decide)
    (z.forward 1) (by omega) b2
  have b4 := neutralBlock (Q := Q) hh z rfl e n (d := 4) (by decide) (by decide) (by decide)
    (z.forward 2) (by omega) b3
  have b5 := neutralBlock (Q := Q) hh z rfl e n (d := 5) (by decide) (by decide) (by decide)
    (z.forward 3) (by omega) b4
  have b6 := neutralBlock (Q := Q) hh z rfl e n (d := 6) (by decide) (by decide) (by decide)
    (z.forward 4) (by omega) b5
  have b7 := neutralBlock (Q := Q) hh z rfl e n (d := 7) (by decide) (by decide) (by decide)
    (z.forward 5) (by omega) b6
  have b8 := neutralBlock (Q := Q) hh z rfl e n (d := 8) (by decide) (by decide) (by decide)
    (z.forward 6) (by omega) b7
  rw [show (8+1)*Q=9^h by omega] at b8
  obtain ⟨f,hf⟩ := z.forward 0
  have b := (hf 0 (by omega)).2.1 H ((hf 0 (by omega)).1 _ (by omega))
  have sm := z.small
  change 512*(U+1)<Q at sm
  omega
end Nonary

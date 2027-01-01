import Classification.General.PreFastReady

/-! Moving the high digit field of the collision construction
places one ordinary clock-one or clock-two input in [3S,4S]. -/
namespace Classification.General.PreFast
open PreTag (F H Window)
open PreTerminal (Mark)

variable {b g K w E R U j N : Nat} {c : Mark}

private theorem ones_digits (hb : 2 ≤ b) (n : Nat) :
    ∃ x, digits b x=n ∧ x < b^n := by
  induction n with
  | zero => exact ⟨0,digits_zero b,by simp⟩
  | succ n ih =>
    obtain ⟨x,eq,lt⟩ := ih
    refine ⟨b*x+1,by rw [digits_digit hb _ _ (by omega),eq],?_⟩
    have := Nat.mul_le_mul_left b (by omega : x+1 ≤ b^n)
    rw [Nat.mul_succ] at this
    rw [Nat.pow_succ']
    omega

private theorem position (hb : 128 ≤ b) (mass : 4 ≤ 2*R) (N : Nat)
    (sample : ∃ k X, PreTag.Packed b k w R U X) :
    ∃ M, ∀ h ≥ M, ∃ k ≥ N, ∃ X, PreTag.Packed b k w R U X ∧
      3*b^h+b^w ≤ X ∧ X+b^w ≤ 4*b^h := by
  have base : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  obtain ⟨n,Y,old⟩ := sample
  have count := old.split 0 (Nat.pow_pos pos)
  rw [F,F,Nat.add_zero,digits_zero] at count
  have div : (Y+U)%(b-1)=0 := by rw [← old.height,H,Nat.mul_mod_right]
  have sy : digits b Y=2*R := by omega
  let L := 2*R-3
  obtain ⟨v,sv,lt⟩ := ones_digits base L
  have vp : 0 < v := by
    by_cases eq : v=0
    · rw [eq,digits_zero] at sv; unfold L at sv; omega
    omega
  let J := 3*b^L+v
  have dj : digits b J=2*R := by
    unfold J
    rw [digits_prefix base _ _ _ lt,digits_small base 3 (by omega),sv]
    unfold L; omega
  refine ⟨L+w+(b-1)*N,?_⟩
  intro h large
  let q := h-L
  let X := J*b^q
  have qpos := Nat.pow_pos (n:=q) pos
  have high := Nat.pow_le_pow_right pos (by unfold q; omega : w ≤ q)
  have fit : 3*b^h+b^w ≤ X ∧ X+b^w ≤ 4*b^h := by
    have more := Nat.le_mul_of_pos_left (b^q) vp
    have room := Nat.mul_le_mul_right (b^q) (by omega : v+1 ≤ b^L)
    rw [Nat.succ_mul,← Nat.pow_add,show L+q=h by unfold q; omega] at room
    unfold X J
    rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_add,show L+q=h by unfold q; omega]
    omega
  have dx : digits b X=2*R := (digits_shift base J q).trans dj
  have dvd : b-1 ∣ X+U := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod,← digits_mod base X,dx,← sy,digits_mod base,Nat.mod_add_mod,div]
  obtain ⟨k,eq⟩ := dvd
  have hk : N ≤ k := Nat.le_of_mul_le_mul_left (by
    have := pow_grows base h
    omega : (b-1)*N ≤ (b-1)*k) (by omega)
  refine ⟨k,hk,X,⟨eq.symm,by omega,?_,?_⟩,fit⟩
  · have := PreTag.width_fit base k
    have := Nat.mul_le_mul_right (b^k) base
    rw [Nat.pow_succ' (n:=k)]
    omega
  intro i small
  unfold X F
  rw [digits_prefix base J q i (Nat.lt_of_lt_of_le small high),dj]
  omega

theorem places (hb : 128 ≤ b) (kind : c.miss=0 ∨ (c.lead=0 ∧ c.gain=0))
    (other : ¬ PreTag.Zero c) (g N : Nat) :
    ∃ M, ∀ h ≥ M, ∃ k ≥ N, ∃ l v, 1 ≤ l ∧ l ≤ 2 ∧ 3*b^h ≤ v ∧ v ≤ 4*b^h ∧
    ∀ {x}, Window b g k c x → x (PreTag.T b k+l)=PreTag.Y b k+v := by
  let K := max 1 c.lead
  obtain ⟨w,E,R,U,J,s,budget,_,_,packed⟩ := PreTag.scales (by omega : 3 ≤ b)
    (by unfold K; omega : 0 < K) g N (F b c.gain+F b (c.miss-1))
  obtain ⟨n,_,sample⟩ := packed w (Nat.le_refl _)
  have := s.limits
  have := s.room
  have := s.fit
  obtain ⟨M,fit⟩ := position hb (by omega) N ⟨n,_,sample⟩
  refine ⟨M,?_⟩
  intro h hh
  obtain ⟨k,hk,X,pack,left,right⟩ := fit h hh
  refine ⟨k,hk,?_⟩
  by_cases pos : 0 < c.lead
  · obtain ⟨f,_,small,out⟩ := s.left (c:=c) (by unfold K; omega) (by omega) (by omega)
    refine ⟨2,X-f,by decide,by decide,by omega,by omega,?_⟩
    intro x run
    have := out pack run
    omega
  unfold PreTag.Zero at other
  have := pack.height
  have := pack.large
  have := s.place
  rw [Nat.zero_mul] at this
  let v := X+U+(b-1)+g-(F b (c.miss-1)+2)
  refine ⟨1,v,by decide,by decide,by unfold v; omega,by unfold v; omega,?_⟩
  intro x run
  exact run.missed (u:=c.miss-1) s.hb (by omega) (by omega) (by omega)
    (by unfold F at budget; omega) (by unfold v; omega)

end Classification.General.PreFast

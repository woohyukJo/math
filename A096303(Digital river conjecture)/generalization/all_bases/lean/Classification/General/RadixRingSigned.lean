import Classification.General.RadixRingMixed

/-! For the two remaining moduli, a half turn negates the small value. The largest low representative has a high counterpart at distance one or two. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem split_shift (power : b-1=2^k*w+w)
    (top : 0<w) (atW : c.atIndex i=w) :
    c.atIndex (i+k)=b-1-w := by
  rw [c.value i,atW,Nat.mod_eq_of_lt (by omega)]
  omega

theorem signed_period (power : b-1=2^k*w+w)
    (high : 1≤k) (low : Low c w) :
    c.len≤2*k := by
  obtain ⟨⟨i,atW⟩,bounds⟩ := low
  have := (c.bounds i).1
  have pos := Nat.pow_pos (n:=k) (by decide : 0<2)
  have step := split_shift power (by omega) atW
  have back : c.atIndex (i+k+k)=c.atIndex i := by
    rw [c.value (i+k),step,complement _ (2^k) w pos (by omega) (by omega)]
    omega
  have := c.returns (by omega : i≤i+k+k) back.symm
  rw [show i+k+k-i=2*k by omega] at this
  exact Nat.le_of_dvd (by omega) this

theorem max_high (price : Prices c L G) (power : b-1=2^k*w+w)
    (high : 7≤k) (small : w=b-1-2*L) : ∃ i, c.atIndex i=L+w := by
  obtain ⟨j,eq⟩ := price.low.1
  have := price.low.2
  have := price.low.pos
  have := price.base
  have twice : 2^k*w=2*L := by omega
  have multiple : (2^k+1)*L=(b-1)*2^(k-1) := by
    have eq : L=2^(k-1)*w := by
      rw [show k=k-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at twice;omega
    have factor : b-1=(2^k+1)*w := by rw [Nat.succ_mul];exact power
    rw [eq,factor];ac_rfl
  have r : 2^k*L=L+w+(2^(k-1)-1)*(b-1) := by
    have p := Nat.le_mul_of_pos_right (b-1) (Nat.pow_pos (n:=k-1) (by decide : 0<2))
    rw [Nat.succ_mul] at multiple
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm (2^(k-1))]
    omega
  refine ⟨j+k,?_⟩
  rw [c.value j,eq,r,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

theorem signed_time (power : b-1=2^k*w+w) (top : 7≤k) (pos : 1≤w) :
    4*k≤cutoff b := by
  have lim : 8*k+4≤2^k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le top
    clear power top
    induction i with
    | zero => decide
    | succ i ih => rw [show 7+i.succ=7+i+1 by omega,Nat.pow_succ];omega
  have := Nat.le_mul_of_pos_right (2^k) pos
  unfold cutoff;omega

end Classification.General.Radix

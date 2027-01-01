import Classification.General.RadixRingPrice

/-! A repeated visit at the next low phase fixes the whole period. All the preceding occurrences needed by the inverse test fit in its first half digit. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem Orbit.prev_period (c : Orbit b) (i j t : Nat) :
    c.back i (j+t*c.len)=c.back i j := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul,← Nat.add_assoc,c.rev_cycle,ih]

theorem Orbit.returns (c : Orbit b) (hl : j≤i)
    (eq : c.atIndex j=c.atIndex i) : c.len∣i-j := by
  have same := c.index_eq.mp eq
  have a := Nat.mod_add_div i c.len
  have b' := Nat.mod_add_div j c.len
  rw [same] at b'
  exact ⟨i/c.len-j/c.len,by rw [Nat.mul_sub];omega⟩

theorem Gap.full (a : Gap c i d) (eq : c.atIndex (i+d)=c.atIndex i) :
    c.len=d ∧ ∀ y, Low c y → y=c.atIndex i := by
  have div := c.returns (Nat.le_add_right i d) eq.symm
  rw [Nat.add_sub_cancel_left] at div
  have le := Nat.le_of_dvd a.pos div
  have pos := c.period.pos
  have left := a.left
  have size : c.len=d := by
    by_cases lt : c.len<d
    · have := a.high c.len pos lt
      rw [c.add_len] at this;omega
    omega
  refine ⟨size,?_⟩
  rintro _ ⟨⟨j,rfl⟩,low⟩
  let m := (j+c.len*i-i)%c.len
  have enough := Nat.le_mul_of_pos_left i pos
  have seen : c.atIndex (i+m)=c.atIndex j := by
    apply c.index_eq.mpr
    rw [show m=(j+c.len*i-i)%c.len by rfl,Nat.add_mod_mod,
      Nat.add_sub_of_le (by omega : i≤j+c.len*i),Nat.add_mul_mod_self_left]
  by_cases zero : m=0
  · rwa [zero,Nat.add_zero,eq_comm] at seen
  have tiny : m<c.len := Nat.mod_lt _ pos
  have := a.high m (by omega) (by omega)
  rw [seen] at this;omega

theorem Arc.full (a : Arc c x x d) : ∀ y, Low c y → y=x := by
  obtain ⟨i,h,rfl,eq⟩ := a
  exact (h.full eq).2

theorem Arc.budget (a : Arc c x y d) (hb : 257≤b) : (d+1)*d≤cutoff b := by
  have pow : 2^(d-1)<b-1 := by
    obtain ⟨z,l,_,eq⟩ := a.facts
    have := z.2
    have := l.pos
    have := Nat.le_mul_of_pos_right (2^(d-1)) (by omega : 0<b-1-2*x)
    omega
  unfold cutoff
  by_cases small : d≤10
  · have := Nat.mul_le_mul (by omega : d+1≤11) small;omega
  have all (n : Nat) (high : 11≤n) : 2*((n+1)*n)+4≤2^(n-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    clear high
    induction j with
    | zero => decide
    | succ j ih =>
      let k := 11+j
      change 2*((k+1)*k)+4≤2^(k-1) at ih
      change 2*((k+1+1)*(k+1))+4≤2^(k+1-1)
      have cost := Nat.mul_le_mul_right k (by unfold k;omega : 4≤k+1)
      rw [Nat.mul_succ (k+1+1),Nat.succ_mul (k+1),
        show k+1-1=k-1+1 by unfold k;omega,Nat.pow_succ]
      omega
  have := all d (by omega);omega

end Classification.General.Radix

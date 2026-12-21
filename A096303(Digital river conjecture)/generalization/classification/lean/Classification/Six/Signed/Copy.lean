import Classification.Six.Signed.Path

namespace Classification.Six.Signed

/-- A positive translated position uses the ordinary update. A borrow
    into its prefix gives exactly the negative branch of the smaller
    comparison, with drift 5k−1. -/
theorem copyStep {k d K e t : Nat} {z : Int} (hk : 2≤k) (hd : d=1 ∨ d=5)
    (pos : 0<t) (hi : t≤6^(k-1)) (lo : -((6^k:Nat):Int)≤z) (up : z<((6^k:Nat):Int)) :
    step K e 0 (d*6^(k-1)+t) ((d*6^k:Nat)+z) =
      (d*6^k:Nat)+step (5*k-1) 0 0 t z := by
  have room := Nat.le_mul_of_pos_left (6^k) (by omega : 0<d)
  have safe : 0≤((d*6^k:Nat):Int)+z := by omega
  have clk : R.s (d*6^(k-1)+t-1)=d+R.s (t-1) := by
    rw [Nat.add_sub_assoc pos]
    have eq : R.s (d*6^(k-1)+(t-1))=R.s d+R.s (t-1) :=
      R.prefixSum d (k-1) _ (by change _<6^(k-1);omega)
    rwa [R.small d (by change d<6;omega)] at eq
  rw [step,if_pos safe,clk,step]
  by_cases ge : 0≤z
  · have eq : R.s (d*6^k+z.toNat)=R.s d+R.s z.toNat :=
      R.prefixSum d k _ (by change _<6^k;omega)
    rw [R.small d (by change d<6;omega)] at eq
    rw [if_pos ge,show (((d*6^k:Nat):Int)+z).toNat=d*6^k+z.toNat by omega,eq]
    omega
  let r := (-1-z).toNat
  have small : r<6^k := by unfold r;omega
  have comp : R.s (6^k-1-r)+R.s r=5*k := R.complement k _ small
  have eq : R.s ((d-1)*6^k+(6^k-1-r))=R.s (d-1)+R.s (6^k-1-r) :=
    R.prefixSum _ k _ (by change _<6^k;omega)
  have shift : d*6^k=(d-1)*6^k+6^k := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  have loc : (((d*6^k:Nat):Int)+z).toNat=(d-1)*6^k+(6^k-1-r) := by unfold r;omega
  rw [if_neg ge,loc,eq,R.small (d-1) (by change _<6;omega),Nat.add_zero]
  unfold r at comp ⊢
  omega

theorem copyPhase {k : Nat} (hk : 3≤k) (d t : Nat) (z : Int) :
    phase 0 (d*6^(k-1)+t) ((d*6^k:Nat)+z) = phase 0 t z := by
  have align : 4 ∣ d*6^(k-1) :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 6^2)
      (Nat.pow_dvd_pow 6 (by omega : 2≤k-1))) d
  have period : 2^(d*6^(k-1))%5=1 := by
    obtain ⟨m,eq⟩ := align
    rw [eq]
    clear eq
    induction m with
    | zero => decide
    | succ n ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  have factor : d*6^k=d*6^(k-1)*6 := by
    rw [Nat.mul_assoc,← Nat.pow_succ,show (k-1).succ=k by omega]
  have same : (((d*6^k:Nat):Int)+z-((d*6^(k-1)+t:Nat):Int)+(0:Nat)+2)%5=
      (z-(t:Int)+(0:Nat)+2)%5 := by omega
  rw [phase,phase,same,Nat.pow_add,Nat.mul_assoc,← Nat.mod_mul_mod,period,Nat.one_mul]

end Classification.Six.Signed

import ZeroCycle.Short.Power
import ZeroCycle.Short.Reverse
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem splitDigit (i p : Nat) : R.s i=R.s (i/b^p)+R.s (i%b^p) := by
  have t := R.prefixSum (i/b^p) p (i%b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

theorem splitPhase (i p : Nat) : R.EqD i ((R.s (i/b^p):Int)+↑(i%b^p)) := by
  have a := R.digitPhase i
  rw [R.splitDigit i p, Int.natCast_add] at a
  exact a.trans ((EqD.refl _).add (R.digitPhase _).symm)

theorem costMod {p i : Nat} (hi : b^p ≤ i) : 1+R.s (i%b^p)≤R.s i := by
  have a := R.s_pos (i/b^p) ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))
  rw [R.splitDigit i p]
  omega

theorem resetCost {u j : Nat} {c : Int} (hu : 1≤u)
    (h : 2*((D*u:Nat):Int)+c+1 ≤ (D*j:Nat))
    {i x : Nat} (q : x≤b^u) (l : b^j≤i) (r : b^j-1-i%b^j ≤ b^u) :
    (R.F x:Int)+c+1 ≤ x+R.s i := by
  have a := R.costMod l
  have e := R.complement j _ (Nat.mod_lt i (R.pow_pos j))
  have f := R.lowInclusive hu q
  have g := R.lowInclusive hu r
  unfold F
  omega

theorem boost {C : Int} {H u j v : Nat} {flag : Bool}
    (hu : 1≤u) (hj : u≤j) (hv : j≤v) (h : 2*((D*u:Nat):Int)+C+1 ≤ (D*j:Nat))
    (size : D*v+C.toNat+2 < b^(v-j))
    (r : R.Rev (C-1) H (b^u) flag) : R.Rev C H (b^v) flag := by
  intro c hc
  let Q := b^u
  let N := b^j
  let L := D*v+C.toNat
  have pos : 0<N := R.pow_pos j
  have fit := R.pow_mono hj
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => R.s (i/N)-1
  let w := fun t => Q+t+1-N
  let g := fun i => if i<N then Q+(N-i)*L else max (f (k i) (i%N)) (w (i%N))
  have m (i : Nat) : i%N<N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have h := (hf (k i) (i%N)).2.1
    change f (k i) (i%N) ≤ Q at h
    have := m i
    unfold g w
    split <;> omega
  have bound (i : Nat) : g i ≤ b^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show D*v+C.toNat+2=L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*b^(v-j)=b^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    change Q≤N at fit
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H≤f (k i) (i%N) := a.1
    have y : H≤Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx ph
  by_cases early : i<N
  · have a := top (i+1)
    have l := R.lowInclusive (by omega : 1≤v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L F at *
    omega
  have xq : x≤Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N≤i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1=N) (xt : x ≤ w (i%N)+1) (l : t≤Q) :
      (R.F x:Int)+c ≤ (g i:Int)+R.s i := by
    have a := R.resetCost (c:=C) hu h xq (by omega : b^j ≤ i)
      (by change N-1-i%N ≤ Q;omega)
    unfold g
    rw [if_neg early]
    omega
  by_cases last : i%N+1=N
  · have q : w (i%N)=Q := by unfold w;omega
    exact small 0 (by omega) (by omega) (Nat.zero_le _)
  have dv : (i+1)/N=i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N=i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  have a : k (i+1)=k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1<N),rem,a] at hx
  by_cases sm : x≤f (k i) (i%N+1)
  · have e := R.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1=R.s (i/N) := by unfold k;omega
    have ready : flag=true → R.EqD x (((i%N:Nat):Int)- (c-((k i+1:Nat):Int))-1) := by
      intro fl
      obtain ⟨n,w⟩ := ph fl
      obtain ⟨a,z⟩ := R.splitPhase i j
      change (i:Int)=(R.s (i/N):Int)+((i%N:Nat):Int)+D*a at z
      exact ⟨a+n,by rw [Int.mul_add];omega⟩
    have q := (hf (k i) (i%N)).2.2 _ sm ready
    change (R.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+R.s (i%N) at q
    have eq := R.splitDigit i j
    change R.s i=R.s (i/N)+R.s (i%N) at eq
    unfold g
    rw [if_neg early]
    omega
  have := m i
  unfold w at hx
  apply small (N-1-i%N) (by omega) (by unfold w;omega)
  omega

end ZeroCycle.Short.Radix

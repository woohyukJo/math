import Classification.Labels

namespace Classification

def OneLabel (b d m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ x y, Permitted d x → Permitted d y →
    l ((x+d)%m)=c → l ((y+d)%m)=c → Meet b d x y

namespace Gate
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D
variable {e x y n q k w m p c : Nat} {l : Nat → Nat}

theorem termIter (d x n : Nat) :
    term b d x n=Radix.iter (R.T d) n x := by
  apply term_eq R.nontriv R.s_zero R.s_div (f:=R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro i z
  rw [Radix.iter_add _ i 1]
  rfl

theorem labelPrefix (hm : m ∣ b-1) (e q k u : Nat) :
    (q*b^k+u+e)%m=(u+(e+R.s q))%m := by
  have a := digits_mod R.nontriv (q*b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div] at a
  have g : R.s (q*b^k)=R.s q := by
    simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q k 0 (R.pow_pos _)
  rw [g] at a
  have h : R.s q%m=(q*b^k)%m := by
    rw [← Nat.mod_mod_of_dvd _ hm,a,Nat.mod_mod_of_dvd _ hm]
  rw [Nat.add_assoc,← Nat.mod_add_mod,← h,Nat.mod_add_mod,
    show R.s q+(u+e)=u+(e+R.s q) by omega]

/-- Run the suffix until its first exit. The output is allowed outside
    the suffix, even when it lies in the next block. -/
theorem exitLift (e q k u v : Nat) (hu : u<b^k)
    (hit : R.Reaches (e+R.s q) u v) (hv : b^k≤v) :
    ∃ z, b^k≤z ∧ z≤v ∧ R.Reaches e (q*b^k+u) (q*b^k+z) ∧
      R.Reaches (e+R.s q) z v := by
  obtain ⟨i,h⟩ := hit
  induction i generalizing u with
  | zero => change u=v at h; omega
  | succ i ih =>
    rw [Radix.iter] at h
    let t := R.T (e+R.s q) u
    have s : R.Reaches e (q*b^k+u) (q*b^k+t) := ⟨1,R.prefixStep e q k u hu⟩
    by_cases ht : t<b^k
    · obtain ⟨z,a,f,g,r⟩ := ih t ht h
      exact ⟨z,a,f,R.reachTrans s g,r⟩
    have a := R.iterLower (e+R.s q) t i
    change Radix.iter _ i t=v at h
    rw [h] at a
    exact ⟨t,by omega,a,s,i,h⟩

/-- One preliminary block sharpens the initial digit-length bound
    to a bound using only the local drift and the suffix length. -/
theorem arrival (hx : Permitted e x) (hcut : x<q*b^k)
    (outer : ∀ i<q*b^k, R.s i+e≤b^k)
    (inner : e+R.s q+D*k≤w+1) :
    ∃ u≤w, R.Reaches e x ((q+1)*b^k+u) := by
  have pos := R.pow_pos k
  obtain ⟨v,hv,g⟩ := R.entry (B:=b^k-1) hx (Nat.le_of_lt hcut)
    (fun i hi => by have := outer i hi;omega)
  have a : 0<e+R.s q ∨ 0<v := by
    have hq : 0<q := by
      by_cases z : q=0
      · rw [z,Nat.zero_mul] at hcut;omega
      omega
    have := R.s_pos _ hq
    omega
  obtain ⟨u,hu,t⟩ := R.entry (d:=e+R.s q) (N:=b^k) (B:=w) a (by omega)
    (fun i hi => by have := R.lowDigits _ _ hi;omega)
  obtain ⟨z,hz,zu,reach,_⟩ := exitLift R _ q k v _ (by omega) t (by omega)
  refine ⟨z-b^k,by omega,?_⟩
  rw [Nat.succ_mul,Nat.add_assoc,Nat.add_sub_of_le hz]
  exact R.reachTrans g reach

/-- A certificate with a finite band of offsets at one boundary. -/
structure Band (e n q k w : Nat) : Prop where
  cutoff : n<q*b^k
  outer : ∀ i<q*b^k, R.s i+e≤b^k
  inner : e+R.s q+D*k≤w+1

theorem enter (table : CycleTable m l p) (hm : 0<m) (dvd : m ∣ b-1)
    (h : Band R e n q k w) (hx : Permitted e x) (hxn : x≤n)
    (lab : l ((x+e)%m)=c) :
    ∃ u≤w, R.Reaches e x ((q+1)*b^k+u) ∧ l ((u+(e+R.s (q+1)))%m)=c ∧
      ∃ i : Nat, 0<i ∧ ((q+1)*b^k+u+e)%(b-1)=(2^i*(x+e))%(b-1) := by
  obtain ⟨u,hu,i,r⟩ := arrival R hx (Nat.lt_of_le_of_lt hxn h.cutoff) h.outer h.inner
  refine ⟨u,hu,⟨i,r⟩,?_,i,?_,?_⟩
  · rw [← labelPrefix R dvd,← r,← termIter,table.invariant R.nontriv hm dvd,lab]
  · by_cases hi : i=0
    · subst i
      change x=(q+1)*b^k+u at r
      rw [Nat.succ_mul] at r
      have := h.cutoff
      omega
    omega
  rw [← r,← termIter,shifted R.nontriv]

/-- A shifted residue after at least one step. In radix seven this
    rules out the odd residues, including at the first controlled entry. -/
def Doubled (base u : Nat) := ∃ z : Nat, u%(base-1)=2*z%(base-1)

theorem sevenEntry {u : Nat} (h : Doubled 7 u) (l : unitLabel (u%3)=1) :
    u%6=2 ∨ u%6=4 := by
  obtain ⟨z,e⟩ := h
  unfold unitLabel at l
  split at l <;> omega

theorem fromBands (table : CycleTable m l p) (hm : 0<m) (dvd : m ∣ b-1)
    (bands : ∀ n : Nat, ∃ q k w J, Band R e n q k w ∧
      ∀ u≤w, l ((u+(e+R.s (q+1)))%m)=c → Doubled b (u+(e+R.s (q+1))) →
        R.Reaches e ((q+1)*b^k+u) J) :
    OneLabel b e m l c := by
  intro x y hx hy lx ly
  obtain ⟨q,k,w,J,h,hit⟩ := bands (x+y)
  have both (z : Nat) (hz : Permitted e z) (zn : z≤x+y) (lz : l ((z+e)%m)=c) :
      ∃ i, term b e z i=J := by
    obtain ⟨u,hu,r,a,i,hi,g⟩ := enter R table hm dvd h hz zn lz
    have even : Doubled b (u+(e+R.s (q+1))) := by
      refine ⟨2^(i-1)*(z+e),?_⟩
      rw [← labelPrefix R (Nat.dvd_refl (b-1)),g,← Nat.mul_assoc,← Nat.pow_succ',
        show (i-1).succ=i by omega]
    obtain ⟨i,g⟩ := R.reachTrans r (hit u hu a even)
    exact ⟨i,(termIter R _ _ _).trans g⟩
  obtain ⟨i,a⟩ := both x hx (by omega) lx
  obtain ⟨j,g⟩ := both y hy (by omega) ly
  exact ⟨i,j,a.trans g.symm⟩

end Gate
end Classification

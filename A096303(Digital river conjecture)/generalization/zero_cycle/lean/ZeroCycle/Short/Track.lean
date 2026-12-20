import ZeroCycle.Short.Entries
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k N c M K e U : Nat}

theorem makeTrack {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (d : Nat) (hd : M+N≤d) (limit : d≤(2*D+1)*N)
    (ph : R.EqD d ((c:Int)+1))
    (cost : ∀ i<M, R.s (d-1-i)+R.s i=D*k+c)
    (endpt : R.s (d-M)=1)
    (tiny : M=N → d=2*N) :
    R.Track k M U (fun i => (M:Int)-1-y (d-i)) := by
  have hi := s.bounds
  have hl := s.kl
  have hu := s.ku
  have hq := s.hn
  have hn := s.small
  have l := s.hk
  have w := R.low
  have z := R.base
  have a := s.hm
  have m := s.time
  have e' := s.he
  have c1 : 1≤c ∧ c≤D := by have := s.hc;omega
  have dk : 5*D≤D*k := by have := Nat.mul_le_mul_left D l;omega
  have p : D*(k+2)=D*k+2*D := by rw [Nat.mul_add];omega
  let v := fun i => y (d-i)
  have hs (i : Nat) (u : i<M) : v (i+1)=R.update K e (d-1-i) (v i) := by
    unfold v
    rw [show d-(i+1)=d-1-i by omega,tr.steps _ (by omega),show d-1-i+1=d-i by omega]
  change R.Track k M U (fun i => (M:Int)-1-v i)
  constructor
  · intro i u h g
    dsimp only at h g ⊢
    have t := R.pairedState (c:=c) hq c1.1 c1.2 (i:=((M:Int)-1-v i).toNat) (by omega)
    rw [← a,show M-1-((M:Int)-1-v i).toNat=(v i).toNat by omega] at t
    have := cost i u
    rw [hs i u]
    unfold F update
    rw [if_pos (by omega : 0≤v i)]
    omega
  · intro i u
    obtain ⟨r,g⟩ := tr.phase (d-i) (by omega)
    obtain ⟨n,x⟩ := R.digitPhase M
    rw [s.pc] at x
    obtain ⟨j,bnd⟩ := ph
    exact ⟨n-r-j,by rw [Int.mul_sub,Int.mul_sub];unfold v;omega⟩
  · intro i u h
    dsimp only at h ⊢
    have high : v i ≤ (M:Int)+U := tr.high (d-i) (by omega)
    let t := (-1-((M:Int)-1-v i)).toNat
    have f := R.prefixSum c k t (by unfold t;omega)
    rw [← hq,← a,show M+t=(v i).toNat by unfold t;omega,R.small c (by omega)] at f
    unfold t at f
    have := cost i u
    rw [hs i u]
    unfold F update
    rw [if_pos (by omega : 0≤v i)]
    omega
  · intro i u h
    dsimp only at h ⊢
    have q := R.costInterior hq l (d-i) (by omega)
    have p1 := R.costInterior hq l (d-1-i+e) (by omega)
    have lo : -(R.s (d-i):Int) ≤ v i := tr.low _ (by omega)
    have small := R.resetDigit l (w:=(-1-v i).toNat) (by omega)
    have e1 := R.s_pos (d-1-i+e) (by omega)
    rw [Nat.mul_sub,show D*3=3*D by omega] at small
    rw [hs i u]
    unfold update
    rw [if_neg (by omega : ¬0≤v i)]
    omega
  · intro i u h base eq
    dsimp only at h ⊢
    have x := tiny (by omega)
    have v1 := R.costReset l hq (d-i) (by omega)
    have v2 := R.costReset l hq (d-1-i+e) (by omega)
    have lo : -(R.s (d-i):Int) ≤ v i := tr.low _ (by omega)
    have small := R.resetDigit l (w:=(-1-v i).toNat) (by omega)
    have := Nat.mul_le_mul_left D (by rw [base];exact R.k₀_bounds.2.1 : k≤6)
    rw [Nat.mul_sub] at small
    rw [hs i u]
    unfold update
    rw [if_neg (by omega : ¬0≤v i)]
    unfold H
    omega
  · intro i _
    have high : v i ≤ (M:Int)+U := tr.high (d-i) (by omega)
    omega
  have lo : -(R.s (d-M):Int) ≤ v M := tr.low _ (by omega)
  omega
end ZeroCycle.Short.Radix

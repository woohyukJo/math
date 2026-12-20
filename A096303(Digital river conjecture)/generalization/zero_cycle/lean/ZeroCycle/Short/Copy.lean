import ZeroCycle.Short.Tail
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def offset (c k : Nat) := c*b^(k-1)

variable {R} {k N c M K e U : Nat}

theorem Setup.offsetTime (s : R.Setup k N c M K e U) :
    R.offset c k + b^(k-1) ≤ N := by
  have h := s.hk
  have d := R.low
  have := s.hc
  have m := Nat.mul_le_mul_right (b^(k-1)) (by have := R.base;omega : c+1≤b)
  rw [Nat.succ_mul,Nat.mul_comm b,← Nat.pow_succ,show (k-1).succ=k by omega,← s.hn] at m
  exact m

theorem Setup.offsetDigits (s : R.Setup k N c M K e U) (i : Nat) (hi : i<b^(k-1)) :
    R.s (R.offset c k+i)=c+R.s i := by
  have := s.hc
  have := R.low
  have := R.base
  unfold offset
  rw [R.prefixSum _ _ _ hi,R.small c (by omega)]

theorem copyPhase {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i : Nat) (hi : i<b^(k-1)) :
    R.EqD (y (R.offset c k+i)-M) ((i:Int)-2) := by
  have a := s.offsetTime
  have m := s.tailTime
  obtain ⟨j,l⟩ := tr.phase (R.offset c k+i) (by omega)
  obtain ⟨q,p⟩ := R.digitPhase M
  have d := s.offsetDigits 0 (R.pow_pos _)
  rw [R.s_zero,Nat.add_zero] at d
  obtain ⟨w,h⟩ := R.digitPhase (R.offset c k)
  rw [d] at h
  rw [s.pc] at p
  exact ⟨w+j-q,by rw [Int.mul_sub,Int.mul_add];omega⟩

theorem copy {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    {n : Nat} (hn : n<b^(k-1)) (lo : ∀ i<N, (M:Int)-1-y i<N) :
    R.Trace (R.param k) 0 n (fun i => y (R.offset c k+i)-M) := by
  intro i hi
  have a := s.offsetTime
  have m := s.tailTime
  have mn := s.bounds
  let t := R.offset c k+i
  have lt : t+1<N := by unfold t;omega
  have bnd := lo (t+1) lt
  have ht := tr.high (t+1) (by omega)
  have us := s.small
  have cl := s.hc
  have d := R.low
  have l := R.base
  let z := y (t+1)-(M:Int)
  have eqz : z=y (t+1)-(M:Int) := rfl
  have cost : R.s t=c+R.s i := s.offsetDigits i (by omega)
  have pre := R.param_eq (by have := s.hk;omega : 0<k)
  change y t-M=R.update _ _ _ z
  rw [tr.steps t (by omega)]
  unfold update
  rw [if_pos (by omega : 0≤y (t+1)),cost]
  split
  next pos =>
    have g := R.prefixSum c k z.toNat (by rw [← s.hn];omega)
    rw [← s.hn,← s.hm,show M+z.toNat=(y (t+1)).toNat by omega,R.small c (by omega)] at g
    omega
  next neg =>
    have f := R.pairedState (c:=c) s.hn (by omega) (by omega) (i:=(-1-z).toNat)
      (by rw [← s.hm];omega)
    rw [← s.hm,show M-1-(-1-z).toNat=(y (t+1)).toNat by omega] at f
    rw [Nat.add_zero i]
    omega

theorem collapseVia {s : R.Setup k N c M K e U} {n : Nat} (hn : n<b^(k-1))
    (P : Int → Prop) (sync : ∃ v, ∀ z, P z → R.EqD z ((n:Int)-2) → R.run (R.param k) 0 0 n z=v)
    (window : ∀ y : Nat → Int, TraceBounds s y →
      (∀ i<N, (M:Int)-1-y i<N) ∧ P (y (R.offset c k+n)-M)) : R.Collapse K e := by
  obtain ⟨v,hv⟩ := sync
  let a := R.offset c k
  have len := s.offsetTime
  have time := s.tailTime
  refine ⟨R.run K e 0 a ((M:Int)+v),?_⟩
  intro x hx aligned
  let y := fun t => R.run K e t (R.U K-t) x
  have tr : R.Trace K e (R.U K) y := by
    intro i hi
    unfold y
    rw [show R.U K-i=1+(R.U K-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  have bnd := s.boundsFor tr (by unfold y;rw [Nat.sub_self,run];exact hx)
    (by unfold y;rw [Nat.sub_self,run];exact aligned)
  obtain ⟨l,z⟩ := window y bnd
  have small := copy bnd hn l
  have hz := R.traceRun small 0 n (by omega)
  rw [Nat.zero_add,Nat.add_zero,hv _ z (copyPhase bnd n hn)] at hz
  have finish := R.traceRun tr 0 a (by unfold a;omega)
  rw [Nat.zero_add,show y a=(M:Int)+v by unfold a;omega] at finish
  exact finish

end ZeroCycle.Short.Radix

import PowerFamily.Reset
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem widenMove {a u v w : Int} (h : R.RevMove a u v) (l : v≤w) : R.RevMove a u w :=
  fun x hx p => by have := h x hx p;omega

def blockCeil (c q t : Nat) : Int :=
  if R.s q ≤ c+1 then R.lowTop (c+1-R.s q) t
  else if D ≤ R.s q then R.resetTop (D-t) else (D:Int)-1

theorem blockRange {c : Nat} (hc : c≤1) (q t : Nat) (ht : t≤D) :
    0≤R.blockCeil c q t ∧ R.blockCeil c q t≤13*D := by
  have := R.low
  have u := R.resetRange (D-t)
  unfold blockCeil
  split
  · exact R.lowRange (by omega) ht
  split <;> omega

theorem endLevel {c : Nat} (hc : c≤1) (q : Nat) :
    (D:Int)-1 ≤ R.blockCeil c q D := by
  have := R.low
  unfold blockCeil
  split
  · exact R.lowBegin (by omega)
  split
  · have := R.resetRange (D-D); omega
  omega

theorem blockMove {c : Nat} (hc : c≤1) (q t : Nat) (ht : t≤D) :
    R.RevMove ((R.s q:Int)+t-c-1) (R.blockCeil c q t)
      (if t>0 then R.blockCeil c q (t-1)
       else if q>0 then R.blockCeil c (q-1) D else (13*D:Nat)) := by
  have l := R.low
  by_cases small : R.s q ≤ c+1
  · let r := c+1-R.s q
    have h := R.lowStep (l:=r) (by unfold r;omega) ht
    rw [show (R.s q:Int)+t-c-1=(t:Int)-r by unfold r;omega]
    unfold blockCeil
    rw [if_pos small,if_pos small]
    apply R.widenMove h
    by_cases z : t=0
    · rw [if_pos z,if_neg (by omega : ¬t>0)]
      split
      next p =>
        rcases R.beforePrefix (q-1) with s|s
        · rw [Nat.sub_add_cancel p] at s
          have := R.s_pos q p
          rw [if_pos (by omega : R.s (q-1)≤c+1)]
          rw [show c+1-R.s (q-1)=r+1 by unfold r;omega]
          exact R.lowShift (by unfold r;omega)
        rw [if_neg (by omega : ¬R.s (q-1)≤c+1),if_pos s]
        have := R.lowEndCap (l:=r) (by unfold r;omega)
        unfold resetTop
        rw [Nat.sub_self,Nat.sub_zero]
        omega
      exact R.lowEndCap (by unfold r;omega)
    rw [if_neg z,if_pos (by omega : t>0)]
    exact Int.le_refl _
  have positive : 1≤(R.s q:Int)+t-c-1 := by omega
  by_cases high : D≤R.s q
  · have h := R.resetStep (D-t) _ positive (by omega)
    rw [show R.blockCeil c q t=(R.resetTop (D-t):Int) by
      unfold blockCeil;rw [if_neg small,if_pos high]]
    apply R.widenMove h
    split
    next g =>
      unfold blockCeil
      rw [if_neg small,if_pos high,show D-(t-1)=D-t+1 by omega]
      exact Int.le_refl _
    next g =>
      have e : R.resetTop (D-t+1) = D-1 := by
        unfold resetTop
        rw [Nat.sub_eq_zero_of_le (by omega : 13≤D-t+1),Nat.zero_mul,Nat.max_eq_left (by omega)]
      rw [e]
      have := R.endLevel hc (q-1)
      split <;> omega
  rw [show R.blockCeil c q t=(D:Int)-1 by unfold blockCeil;rw [if_neg small,if_neg high]]
  apply R.widenMove (R.revStable positive)
  split
  · unfold blockCeil;rw [if_neg small,if_neg high];omega
  have := R.endLevel hc (q-1)
  split <;> omega

def limitAt (c : Nat) : Nat → Int
  | 0 => 13*D
  | i+1 => R.blockCeil c (i/b) (i%b)

theorem limitRange {c : Nat} (hc : c≤1) (i : Nat) :
    0≤R.limitAt c i ∧ R.limitAt c i≤13*D := by
  cases i with
  | zero => rw [limitAt];omega
  | succ i =>
    have := R.base
    have := Nat.mod_lt i R.pos
    exact R.blockRange hc _ _ (by omega)

theorem limitStep {c : Nat} (hc : c≤1) (i : Nat) :
    R.RevMove ((R.s i:Int)-c-1) (R.limitAt c (i+1)) (R.limitAt c i) := by
  have p := R.base
  have l := Nat.mod_lt i R.pos
  have h := R.blockMove hc (i/b) (i%b) (by omega)
  rw [limitAt,R.s_div i,Int.natCast_add]
  apply R.widenMove h
  cases i with
  | zero =>
    rw [limitAt,Nat.zero_mod,Nat.zero_div]
    split
    · omega
    omega
  | succ j =>
    rw [limitAt]
    have e := Nat.div_add_mod j b
    have d := Nat.mod_lt j R.pos
    by_cases g : j%b+1<b
    · have a : (j+1)/b=j/b := by
        conv => lhs;rw [show j+1=b*(j/b)+(j%b+1) by omega,Nat.mul_add_div R.pos,Nat.div_eq_of_lt g,Nat.add_zero]
      have a' : (j+1)%b=j%b+1 := by
        conv => lhs;rw [show j+1=b*(j/b)+(j%b+1) by omega,Nat.mul_add_mod,Nat.mod_eq_of_lt g]
      rw [a,a',if_pos (by omega : j%b+1>0),Nat.add_sub_cancel]
      exact Int.le_refl _
    have := Nat.zero_le (j/b)
    have a : j+1=b*(j/b+1) := by rw [Nat.mul_succ];omega
    rw [a,Nat.mul_mod_right,Nat.mul_div_cancel_left _ R.pos,if_neg (by omega : ¬0>0),
      if_pos (by omega : j/b+1>0),Nat.add_sub_cancel,show j%b=D by omega]
    exact Int.le_refl _

theorem revOne : R.Rev 1 R.M (R.M+13*D) true := by
  intro c hc
  by_cases neg : c≤ -1
  · obtain ⟨f,hf⟩ := R.revMinus c neg
    exact ⟨f, fun i => ⟨(hf i).1,by have := hf i;omega,(hf i).2.2⟩⟩
  let f := fun i => R.M+(R.limitAt c.toNat i).toNat
  have small : c.toNat≤1 := by omega
  refine ⟨f,?_⟩
  intro i
  have a := R.limitRange small i
  have w := R.limitRange small (i+1)
  unfold f
  refine ⟨by omega,by omega,?_⟩
  intro x hx ph
  have e : R.EqD x ((R.s i:Int)-c.toNat-1) := by
    obtain ⟨n,p⟩ := ph rfl
    obtain ⟨m,q⟩ := R.digitPhase i
    exact ⟨m+n,by rw [Int.mul_add];omega⟩
  have t := R.limitStep small i x (by omega) e
  omega
end PowerFamily.Radix

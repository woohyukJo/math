import PowerFamily.BigGap
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

section
variable (rd : R.D=16)
include rd

theorem digits17 : b=17 ∧ R.M=289 ∧ R.B=4913 ∧ R.loss=39 := by
  have e : b=17 := by rw [R.base,rd]
  rw [loss,B,M,e]
  decide

theorem high17 (x : Nat) (l : x≤24) : R.F x≤32 := by
  have e := (R.digits17 rd).1
  unfold F
  by_cases t : x<b
  · rw [R.small _ t];omega
  have h := R.digit 1 (x-b) (by omega)
  rw [Nat.mul_one,show b+(x-b)=x by omega,R.small 1 R.nontriv] at h
  omega

theorem weight17 (m a : Nat) (hm : m≤9) (ha : 1≤a) (ha' : a≤16)
    (x : Nat) (lo : 4913*m+289*a ≤ x+25) (hi : x<4913*(m+1)) :
    m+a ≤ R.s x := by
  obtain ⟨r,g,_,_⟩ := R.digits17 rd
  have eq : b^2=289 := g
  have t := R.splitDigit x 2
  rw [eq] at t
  have z := R.s_div (x/289)
  rw [r] at z
  have u : (x/289)/17=m := by omega
  rw [u,R.small m (by omega)] at z
  by_cases h : x%289=0
  · omega
  have := R.s_pos (x%289) (by omega)
  omega

theorem near17 (m a : Nat) (hm : m≤9) (ha : 1≤a) (ha' : a≤16) :
    R.s (4913*m+289*a-1)=m+a-1+32 := by
  obtain ⟨r,g,_,_⟩ := R.digits17 rd
  have h := R.belowPrefix (17*m+a) 2 (by omega)
  rw [show b^2=289 from g,show (17*m+a)*289=4913*m+289*a by omega,
    show 17*m+a-1=b*m+(a-1) by rw [r];omega,R.digit _ _ (by omega),
    R.small m (by omega)] at h
  omega

theorem nearGroup {v : Nat → Int} (h : R.Rising v) (m a q e : Nat)
    (hm : m≤9) (ha : 1≤a) (ha' : a≤16) (hq : q≤3) (he : e≤16) (budget : q+e≤m+a+6)
    (enter : ((4913*m+289*a:Nat):Int) ≤ v (4913*q+289*(e+1)))
    (small : ∀ j≤289, v (4913*q+289*e+j) < ((4913*(m+1):Nat):Int)) :
    ∀ j≤289, ((4913*m+289*a:Nat):Int) ≤ v (4913*q+289*e+j)+25 := by
  obtain ⟨r,g,c,_⟩ := R.digits17 rd
  let A := 4913*m+289*a
  let base := 4913*q+289*e
  have aux (j n : Nat) (len : j+n=289) : (A:Int) ≤ v (base+j)+25 := by
    induction n generalizing j with
    | zero =>
      rw [show base+j=4913*q+289*(e+1) by unfold base;omega]
      unfold A;omega
    | succ n ih =>
      have l := ih (j+1) (by omega)
      rw [← Nat.add_assoc] at l
      let i := base+j
      have v0 : 0 ≤ v (i+1) := by unfold i A at *;omega
      have u := (h.positive i (by unfold i base;omega) v0).2
      have digit := R.groupDigits (q:=q) (e:=e) (t:=j) (by omega) (by omega) (by omega)
      rw [g,c,Nat.mul_comm q,Nat.mul_comm e] at digit
      change R.s i=_ at digit
      have db := R.lowDigits 2 j (by change _<R.M;omega)
      change (A:Int) ≤ v i+25
      by_cases high : (A:Int)≤v (i+1)
      · have z := small (j+1) (by omega)
        rw [← Nat.add_assoc] at z
        change v (i+1) < _ at z
        have t := R.weight17 rd m a hm ha ha' (v (i+1)).toNat (by unfold A at *;omega) (by omega)
        omega
      let w := A-1-(v (i+1)).toNat
      have hw : w≤24 := by unfold w i;omega
      have bnd := R.high17 rd _ hw
      have t := R.subadd (v (i+1)).toNat w
      rw [show (v (i+1)).toNat+w = 4913*m+289*a-1 by unfold w A at *;omega,
        R.near17 rd m a hm ha ha'] at t
      unfold F at bnd
      unfold w at *
      omega
  intro j hj
  exact aux j (289-j) (by omega)
end
end PowerFamily.Radix

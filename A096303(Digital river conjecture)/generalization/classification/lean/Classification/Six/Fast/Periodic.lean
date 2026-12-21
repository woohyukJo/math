import Classification.Six.Fast.Below

namespace Classification.Six.Fast

/-- The displacement from 6t is stored one unit above its signed value. -/
private def delta (j : Nat) := [8,7,5,6,8,7,0,6,8,7,5,6].getD j 0

private def value (t : Nat) := 6*t+delta (t%12)-1

/-- Group three periods. The input position fits three digits and the
    clock fits two, so higher digits cancel throughout this group. -/
private theorem group : ∀ v : Fin 36, value v.val<216 ∧
    value (v.val+1)+dig v.val=value v.val+dig (value v.val)+3 := by
  decide +kernel

private theorem addGroup (n v : Nat) : value (n*36+v)=n*216+value v := by
  have pos : 0<6*v+delta (v%12) := by
    by_cases zero : v=0
    · subst v;decide
    omega
  unfold value
  rw [show (n*36+v)%12=v%12 by omega]
  omega

private theorem groupStep {m t : Nat} (hm : 2≤m) (lt : t<6^m) :
    value t<6*6^m ∧ value (t+1)+R.s (6^m+t)=value t+R.s (value t)+4 := by
  let n := t/36
  let v := t%36
  have eq : n*36+v=t := by unfold n v;omega
  have rem : v<36 := Nat.mod_lt _ (by decide)
  have div : 36 ∣ 6^m := Nat.pow_dvd_pow 6 hm
  have room : (n+1)*36≤6^m := by omega
  have base : value v<216 ∧ value (v+1)+dig v=value v+dig (value v)+3 :=
    group ⟨v,rem⟩
  rw [← digEq v (by omega),← digEq (value v) (by omega)] at base
  have height : value t=n*216+value v := by rw [← eq,addGroup]
  have next : value (t+1)=n*216+value (v+1) := by rw [← eq,Nat.add_assoc,addGroup]
  have position : R.s (value t)=R.s n+R.s (value v) := by
    rw [height];exact R.prefixSum n 3 (value v) base.1
  have clock : R.s t=R.s n+R.s v := by
    rw [← eq];exact R.prefixSum n 2 v rem
  have lead : R.s (1*6^m+t)=R.s 1+R.s t := R.prefixSum 1 m _ lt
  rw [Nat.one_mul,R.small 1 R.nontriv] at lead
  omega

theorem periodic {h : Nat} (hh : 22≤h) :
    Below 4 (6^h) (6^(h-1)) 7 (2*6^(h-1)) (6^h+7) := by
  let Q := 6^(h-1)
  have hm : 2≤h-1 := by omega
  have size : 6^h=6*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have div : 12 ∣ Q := Nat.dvd_trans (by decide : 12 ∣ 6^2) (Nat.pow_dvd_pow 6 hm)
  have endp : value Q=6^h+7 := by
    rw [value,Nat.mod_eq_zero_of_dvd div,show delta 0=8 by decide];omega
  suffices run : ∀ n t, t+n=Q → Below 4 (6^h) (Q+t) (value t) (2*Q) (6^h+7) from
    run Q 0 (Nat.zero_add Q)
  intro n
  induction n with
  | zero =>
    intro t time
    rw [show t=Q by omega,endp,show Q+Q=2*Q by omega]
    exact .refl _ _
  | succ n ih =>
    intro t time
    obtain ⟨small,eq⟩ := groupStep hm (by change t<Q;omega : t<6^(h-1))
    exact .step (by rw [size];exact small) eq (ih (t+1) (by omega))

end Classification.Six.Fast

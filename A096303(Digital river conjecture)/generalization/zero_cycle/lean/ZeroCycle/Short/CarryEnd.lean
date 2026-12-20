import ZeroCycle.Short.Boundary
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Recovered (v : Nat → Nat) (l n : Nat) :=
  ∃ t, l≤t ∧ t≤n ∧ t≤v t ∧ R.Safe v l t

theorem backStep {v : Nat → Nat} {t n : Nat} (h : R.s t≤R.F (v t)+1)
    (g : R.Recovered v (t+1) n) : R.Recovered v t n := by
  obtain ⟨i,l,u,a,s⟩ := g
  exact ⟨i,by omega,u,a,R.prepend h s⟩

theorem finishAt {v : Nat → Nat} {t n : Nat} (l : t≤n) (a : t≤v t) :
    R.Recovered v t n := ⟨t,by omega,l,a,fun i h h' => by omega⟩

theorem carryEnd {k p C l U u : Nat} {v : Nat → Nat}
    (hp : R.s (p+1)=R.s p+1) (hc : C=(p+1)*b^k)
    (hs : R.Follows v l) (hl : l≤C) (hbound : C≤v C+U) (ha : R.EqD (v C) C)
    (room : U+1≤b^k) (digits : ∀ x<U, R.s x ≤ D*u)
    (gap : U≤(D-1)*(D*(k-u))) (short : u≤k) (len : D≤b^k) :
    R.Recovered v C (C+b^k) := by
  let δ := D*(k-u)
  have de : δ+D*u=D*k := by
    unfold δ;rw [← Nat.mul_add,Nat.sub_add_cancel short]
  have cap : U ≤ (D-1)*δ := gap
  have big := R.low
  have eq : C=p*b^k+b^k := by rw [hc,Nat.succ_mul]
  have aux (n j : Nat) (e : j+n=D-1) (a : R.EqD (v (C+j)) (C+j:Nat))
      (hb : C+j+j*δ ≤ v (C+j)+U) : R.Recovered v (C+j) (C+b^k) := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at e
      subst j
      exact R.finishAt (by omega) (by omega)
    | succ n ih =>
      by_cases met : C+j≤v (C+j)
      · exact R.finishAt (by omega) met
      have lag := a.symm.step (by omega)
      have left : v (C+j)<C := by omega
      let x := C-1-v (C+j)
      have hx : x<U := by unfold x;omega
      have d := R.leftDigits (p:=p) (k:=k) (t:=v (C+j)) (by omega) (by omega)
      rw [← hc] at d
      change R.s (v (C+j))+R.s x=_ at d
      have clk : R.s (C+j)=R.s p+1+j := by
        rw [hc,R.prefixSum _ _ _ (by omega),hp,R.small j (by have := R.base;omega)]
      have t := digits x hx
      have safe : R.s (C+j) ≤ R.F (v (C+j))+1 := by unfold F;omega
      have next := R.nextAligned hs (by omega) a safe
      have raw : v (C+j)+δ ≤ v (C+j+1)+j := by
        have := hs (C+j) (by omega)
        unfold F at *
        omega
      have q : R.EqD ((v (C+j):Int)+δ+1) (v (C+j+1)) := by
        obtain ⟨m,g⟩ := a
        obtain ⟨r,h⟩ := next
        exact ⟨m+(k-u:Nat)-r,by rw [Int.mul_sub,Int.mul_add];unfold δ;omega⟩
      have faster : v (C+j)+δ+1≤v (C+j+1) := by
        by_cases z : v (C+j+1)<v (C+j)+δ+1
        · have := q.step (by omega);omega
        omega
      apply R.backStep safe
      apply ih (j+1) (by omega) next
      rw [← Nat.add_assoc C,Nat.succ_mul]
      omega
  exact aux (D-1) 0 (by omega) ha (by simp;exact hbound)

end ZeroCycle.Short.Radix

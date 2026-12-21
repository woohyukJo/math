import Classification.Decimal.PairCycle.Late
import Classification.Decimal.PairCycle.LagShift

namespace Classification.Decimal.PairCycle

variable {n i x y : Nat}

theorem smallEnd (hn : 4≤n) (low : x≤240) (p : Lag i x (10^n) y) : y≤240 := by
  by_cases eq : n=4
  · subst n;exact lagShort low p
  let a := 10^(n-4)-2
  have g : 10≤10^(n-4) := D.pow_mono (by omega : 1≤n-4)
  have span : 10000+(a+1)*10000=10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ=10^(n-4) by unfold a;omega,
        show 10000=10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t≤a) :
      Block 3 1 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0<D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=0) (d':=D.s (t+1)-1) (by decide) _ _ (weak (.inl rfl))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000≤i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (lagShort low l) r.tag r.track).2 span.symm

theorem quarter (hn : 4≤n) (low : x≤9*n+40) (p : Lag i x (10^n) y) :
    4*y≤10^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n≤22
    · have t := smallEnd hn (by omega) p
      have : 10000≤10^n := D.pow_mono hn
      omega
    let m := n-2
    have eq : n=m+2 := by unfold m;omega
    have big : 300*(m+1)+600<10^(m+1) := Reverse.growth D _ (by omega)
    have a : ∃ t v, 10^(m+1)≤t ∧ 40*v≤37*10^(m+1) ∧ Lag t v (10^n) y := by
      by_cases late : 10^(m+1)≤i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1)<10^n := D.powStrict (by omega : m+1<n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^(m+1)) lt
      have t := lastTenth (by omega : 4≤m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22≤m+1) lo (by rw [eq];exact Nat.le_refl _) gap (by decide) q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.PairCycle

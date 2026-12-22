import Classification.Six.Late
import Classification.Six.LagShift

namespace Classification.Six
variable {i x n y : Nat}

theorem lagSmall (hn : 4≤n) (low : x≤110) (p : Lag i x (6^n) y) : y≤110 := by
  by_cases eq : n=4
  · subst n;exact lagShort low p
  have g : 6≤6^(n-4) := R.pow_mono (by omega : 1≤n-4)
  have blocks := suffix (a:=1) (c:=1) (d:=0) (B:=0) (q:=1) (n:=4) (m:=n)
    (by decide) hn (by omega) (by intro;omega) (by
      intro t ht _
      have := R.s_pos t ht
      rw [R.s_zero];omega) (weak (by unfold Kind;decide : Kind 1 0))
  rw [Nat.one_mul,show 6^4=1296 by decide,show smallFloor 1=110 by decide] at blocks
  have large : 7776≤6^n := R.pow_mono (by omega : 5≤n)
  by_cases late : 1296≤i
  · have h := (blocks late (by omega) (by omega) p.tag p.track).2 (by omega);omega
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤1296) (by omega)
  have := lagShort low l
  have h := (blocks (Nat.le_refl _) (by omega) (by omega) r.tag r.track).2 (by omega)
  omega

theorem third (hn : 4≤n) (low : x≤5*n+20) (p : Lag i x (6^n) y) :
    3*y≤6^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n≤18
    · have t := lagSmall hn (by omega) p
      have : 1296≤6^n := R.pow_mono hn
      omega
    let m := n-2
    have eq : n=m+2 := by unfold m;omega
    have big : 300*(m+1)+600<6^(m+1) := Reverse.growth R _ (by omega)
    have a : ∃ t v, 6^(m+1)≤t ∧ 9*v≤8*6^(m+1) ∧ Lag t v (6^n) y := by
      by_cases late : 6^(m+1)≤i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 6^(m+1)<6^n := R.powStrict (by omega : m+1<n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤6^(m+1)) lt
      have t := lastSixth (by omega : 4≤m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by unfold Kind;decide : Kind 1 0) rfl (by omega : 18≤m+1) lo
      (by rw [eq];exact Nat.le_refl _) gap q.tag q.track
    rw [eq,Nat.pow_succ'];omega

end Classification.Six

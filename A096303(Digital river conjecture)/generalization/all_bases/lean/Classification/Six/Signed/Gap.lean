import Classification.Six.Signed.GapScan
import Classification.Six.Lag
import Classification.Six.Late

namespace Classification.Six.Signed

private theorem initialGap {i x y : Nat} (low : x≤3885) (p : Lag i x 7776 y) :
    y≤7275 := by
  by_cases below : y<6480
  · omega
  have tail : ∃ t v, 6480≤t ∧ v≤6480 ∧ Lag t v 7776 y := by
    by_cases late : 6480≤i
    · exact ⟨i,x,late,by omega,p⟩
    obtain ⟨z,_,q,lag⟩ := p.cut (by omega : i≤6480) (by decide)
    exact ⟨6480,z,by decide,by omega,q⟩
  obtain ⟨t,v,start,small,q⟩ := tail
  obtain ⟨a,b,h,r⟩ := Six.strip (by decide : 1≤4) (by decide : 6^4 ∣ 6480)
    (by decide) start (by omega) q (by decide) (by omega)
  have := lagShort (by omega) r
  omega

/-- After the initial 1296 clocks the prefix cost is at least two,
    enough for the coefficient-zero estimate above the pivot 7776. -/
private theorem middle {n i x j y : Nat} (hn : 5≤n) (start : 6^n+1296≤i)
    (low : x≤7776+110) (stop : j≤6^(n+1)) (p : Lag i x j y) :
    y≤7776+276 := by
  have len : n+1-4=n-4+1 := by omega
  have size : 0<6^(n-4) := R.pow_pos _
  have later : 6^(n-4)+1<6^(n+1-4) := by rw [len,Nat.pow_succ'];omega
  have block := Six.suffix (B:=7776) (c:=1) (d:=0)
    (by decide : 1≤4) (by omega : 4≤n+1) later (by
      intro z below
      have : R.s z≤25 := R.lowDigits 5 z below
      change z+R.s z+1≤7776+110+0
      omega) (by
      intro t lo hi
      rw [len,Nat.pow_succ'] at hi
      have := Six.charge lo hi
      rw [show R.s 7776=1 from R.powSum 5]
      omega) (weak (by unfold Kind;decide : Kind 1 0))
  rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega : 4≤n),
    show 6^4=1296 by decide,show smallFloor 1=110 by decide] at block
  exact (block start (by omega) low p.tag p.track).1

theorem gap {n i x y : Nat} (hn : 5≤n) (low : x≤3885) (p : Lag i x (6^n) y) :
    y≤7275 := by
  induction n generalizing i x y with
  | zero => omega
  | succ n ih =>
    by_cases first : n=4
    · subst n
      exact initialGap low p
    have big : 5≤n := by omega
    have room : 7776≤6^n := R.pow_mono big
    have scale : 6^(n+1)=6*6^n := Nat.pow_succ'
    by_cases late : 6^(n+1)≤i+150
    · exact closing big late (by omega) (.inr low) p.tag p.track
    let J := 6^(n+1)-150
    have last : J+150=6^(n+1) := by unfold J;omega
    obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤J) (by omega)
    apply closing big (by omega : 6^(n+1)≤J+150) _ (.inl last) r.tag r.track
    by_cases fresh : 6^n+1296≤i
    · exact middle big fresh (by omega) (by omega) l
    obtain ⟨v,a,b,_⟩ := l.cut (by omega : i≤6^n+1296) (by omega)
    apply middle big (Nat.le_refl _) _ (by omega) b
    by_cases enter : 6^n≤i
    · exact opening big enter rfl (by omega) (.inr low) a.tag a.track
    obtain ⟨w,left,right,_⟩ := a.cut (by omega : i≤6^n) (by omega)
    exact opening big (Nat.le_refl _) rfl (ih big low left) (.inl rfl) right.tag right.track

end Classification.Six.Signed

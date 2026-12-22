import Classification.Six.Rows.Progress
import Classification.Six.Rows.ForceFour
import Classification.Six.Rows.Early
import Classification.Six.Rows.Calm

namespace Classification.Six.Rows

variable {h t x : Nat} {f : Nat → Nat}

theorem fourth (s : Sort.Scale h f) (g : State h f 3 1 t x)
    (time : t≤2*6^(h-2)+1) (small : x≤5*h+4) :
    ∃ j v : Nat, 6^(h-1)+6^(h-7)<j ∧ j<6^h ∧ v≤5*h+4 ∧
      State h f 3 2 j v ∧ Walk h 3 t x j v := by
  have hh := s.big
  obtain ⟨i,u,early,low,b,p,recent⟩ := beginFour s g (by omega) small
    (fun lt => progress s g (by omega) (fresh s g (by omega)))
  obtain ⟨k,y,bound,hit,r⟩ := forceFour s early low b.tag.mark
  obtain ⟨j,v,_,last,cap,q,d,w⟩ := cross s b bound hit r
  refine ⟨j,v,?_,by omega,cap,d,p.trans w⟩
  obtain ⟨a,z,entry,m,tail⟩ := recent (by omega)
  rw [Int.toNat_ofNat] at tail
  have : 300*(h-18)+600<6^(h-18) := Reverse.growth R _ (by omega)
  by_cases late : 6^(h-1)+6^(h-7)<j
  · exact late
  have := (windows (by omega : 88≤h) (by omega : z≤6^(h-18))).2.1
    (by omega : j+1≤6^(h-1)+6^(h-7)+1) m (tail.trans q)
  omega

theorem secondRow (s : Sort.Scale h f) (g : State h f 3 3 0 x)
    (low : 4*6^(h-1)≤x+6*h+1) :
    ∃ z, State h f 2 2 0 z ∧ z.toNat≤6*h ∧
      R.Reaches (Sort.inner h) (point h 3 0 x) (point h 2 0 z) := by
  have hh := s.big
  obtain ⟨t,v,time,small,state,a⟩ := earlyThird s g low
  obtain ⟨j,u,late,_,cap,b,r⟩ := fourth s state time small
  have cut : (6^6+1)*6^(h-7)≤j := by
    rw [Nat.succ_mul,← Nat.pow_add,show 6+(h-7)=h-1 by omega]
    omega
  have cost (t : Nat) (lo : 6^6+1≤t) (hi : t<6^7) : 3≤2-1+R.s t := by
    have := charge (m:=6) lo hi
    omega
  obtain ⟨z,fresh,q,bound⟩ := calm s b (by unfold Label;decide : Label 2 2) cut cost (by omega)
  refine ⟨z,switch s fresh (by decide),bound,?_⟩
  rw [← boundary (by decide : 0<3 ∧ 3≤4) h z]
  exact a.trans (r.trans q)

end Classification.Six.Rows

import Classification.OctalMerge

namespace Classification.Octal

theorem residue (v : Nat) : v%7=O.s v%7 := by
  obtain ⟨k,g⟩ := O.congrS v
  change v=O.s v+7*k at g
  omega

theorem multiple (q n l : Nat) : (q*8^n*8^l)%7=O.s q%7 := by
  have g (v j : Nat) : O.s (v*8^j)=O.s v := by
    have t : O.s (v*8^j+0)=O.s v+O.s 0 := O.prefixSum v j 0 (O.pow_pos _)
    simpa only [Nat.add_zero,O.s_zero] using t
  rw [residue,g,g]

theorem power (h : Nat) : 8^h%7=1 := by
  rw [residue,show O.s (8^h)=1 from O.powSum h]

theorem prefixPair (k : Nat) : ∃ q, O.s q=k ∧ O.s (q+1)=k+1 := by
  refine ⟨8*O.ones k,?_,?_⟩
  · have g : O.s (8*O.ones k+0)=O.s (O.ones k)+0 := O.digit _ _ O.pos
    simpa only [Nat.add_zero,(O.onesSpec k).1] using g
  have g : O.s (8*O.ones k+1)=O.s (O.ones k)+1 := O.digit _ _ O.nontriv
  rw [g,(O.onesSpec k).1]

/-- Every sufficiently large l works. The prefix used to realize
    the digit sum ends in a 1. -/
theorem scales (p : Data) (hp : p=first ∨ p=second) (e l : Nat)
    (hl : 5≤l) (he : e≤l) :
    ∃ s : Scale p, s.l=l ∧ s.n=(p.hi-p.lo)*8^l+p.extra ∧ l≤s.h ∧
      ∃ τ, Gate.Placement O e s.h p.a s.d τ := by
  let W := 7*8^l
  let n := (p.hi-p.lo)*8^l+p.extra
  have grow (m : Nat) : m<8^m := O.grows m
  have lower (m : Nat) (hm : 5≤m) : 32768≤8^m :=
    Nat.pow_le_pow_right (by decide : 0<8) hm
  have low := lower l hl
  have wide : W=7*8^l := rfl
  have := grow l
  have data : 5≤n ∧ 2≤p.lo*W+p.K ∧ p.lo*W+7*n=p.hi*W+7*p.extra ∧
      (p.rem+p.K)%7=1 ∧ p.loss+2=p.a+7 ∧ p.a≤2 ∧
      e+p.loss<p.slope*W ∧ p.slope*W≤2*W := by
    rcases hp with rfl|rfl <;> simp [n,first,second,W] <;> omega
  obtain ⟨hn,sw,diff,modu,loss,ca,dl,du⟩ := data
  have high := lower n hn
  obtain ⟨q,dq,dc⟩ := prefixPair (p.lo*W+p.K-2)
  have up : O.s (q+1)+1=p.lo*W+p.K := by omega
  have down : O.s q+2=p.lo*W+p.K := by omega
  let X := (q+1)*8^n*8^l
  let L := X-2100*W
  have size : 4600*W≤X := by
    have cap := Nat.mul_le_mul_right (8^l) high
    have top := Nat.mul_le_mul_right (8^l)
      (Nat.le_mul_of_pos_left (8^n) (show 0<q+1 by omega))
    unfold X;omega
  have center : L+2100*W=X := by unfold L;omega
  have lb : 2500*W≤L := by omega
  have div : (L+p.initial*W+p.rem)%7=0 := by
    have g : X%7=O.s (q+1)%7 := multiple _ _ _
    have a (t : Nat) : t*W=7*(t*8^l) := by rw [wide,Nat.mul_left_comm]
    rw [a p.initial]
    rw [a p.lo] at up
    omega
  let h := (L+p.initial*W+p.rem)/7
  have start : L+p.initial*W+p.rem=7*h := by unfold h;omega
  have large : l≤h := by omega
  have big : 300*h+600<8^h := Reverse.growth O h (by omega)
  have room : L+2200*W+32768<8^h := by omega
  have fits : 7*h+p.a≤8^h := by omega
  let d := p.slope*W-p.loss
  have change : d+p.loss=p.slope*W := by unfold d;omega
  let s : Scale p := ⟨h,d,W,L,l,n,q,wide,low,high,center,up,down,diff,start,change,room,fits⟩
  refine ⟨s,rfl,rfl,large,?_⟩
  have residueD : d+p.loss=7*(p.slope*8^l) := by rw [change,wide,Nat.mul_left_comm]
  have := power h
  let τ := (8^h+1-(d+7*h+p.a))/7
  change ∃ τ, Gate.Placement O e h p.a d τ
  refine ⟨τ,?_,?_,?_,?_⟩
  · change 61≤8^h;omega
  · omega
  · unfold τ;omega
  change d+7*τ+7*h+p.a=8^h+1
  unfold τ;omega

end Classification.Octal

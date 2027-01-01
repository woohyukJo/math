import Classification.General.RadixRingSigned

/-! At the least high phase the inverse walk must fall twice and cannot do so. This excludes every full circle of failed tests in bases at least 257. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem Walk.fall (path : Walk c i f N V)
    (bound : b-1<2*R) (price : 2*R≤b-1+2)
    (low : R+1≤V 0) (upper : V 0≤R+2)
    (last : j≤N) : R+1≤V j ∧ V j≤R+2 ∧ ∀ k≤j, V j≤V k := by
  induction j with
  | zero =>
    exact ⟨low,upper,by intro k l;rw [show k=0 by omega];omega⟩
  | succ j ih =>
    obtain ⟨l,r,more⟩ := ih (by omega)
    have step := path.step j last
    unfold Move at step
    refine ⟨by omega,by omega,?_⟩
    intro k le
    by_cases eq : k=j+1
    · subst k;exact Nat.le_refl _
    have := more k (by omega);omega

theorem Walk.blocked (path : Walk c i f N V) (atR : c.atIndex i=R)
    (bound : b-1<2*R) (price : 2*R≤b-1+2)
    (low : R+1≤V 0) (upper : V 0≤R+2)
    (last : 2*c.len≤N) : False := by
  have pos := c.period.pos
  have strict (j : Nat) (hi : j+1≤N) (same : c.back i (j+1)=R) :
      V (j+1)<V j := by
    have a := path.fall bound price low upper (by omega : j≤N)
    have step := path.step j hi
    rw [same] at step
    unfold Move at step;omega
  have first := strict (c.len-1) (by omega) (by
    rw [Nat.sub_add_cancel pos,← Nat.zero_add c.len,c.rev_cycle,c.rev_zero,atR])
  have next := strict (c.len+c.len-1) (by omega) (by
    rw [Nat.sub_add_cancel (by omega : 1≤c.len+c.len),c.rev_cycle,← Nat.zero_add c.len,
      c.rev_cycle,c.rev_zero,atR])
  rw [Nat.sub_add_cancel pos] at first
  rw [Nat.sub_add_cancel (by omega : 1≤c.len+c.len)] at next
  have := path.fall bound price low upper (by omega : c.len-1≤N)
  have := path.fall bound price low upper (by omega : c.len+c.len≤N)
  have := (path.fall bound price low upper (by omega : c.len+c.len-1≤N)).2.2 c.len (by omega)
  omega

theorem Prices.signed (price : Prices c L G) (power : b-1=2^k*w+w)
    (high : 7≤k) (small : w=b-1-2*L) (low : Low c w) (fit : w≤2) : False := by
  obtain ⟨i,eq⟩ := max_high price power high small
  obtain ⟨f,V,l,r,path⟩ := price.path i
  have hb := price.base
  have prev := price.choice i
  have := price.floor i
  have := price.top i
  have := price.low.2
  have := low.pos
  have bound : b-1<2*(L+w) := by omega
  have size : 2*(L+w)≤b-1+2 := by omega
  have big : L+w<f := by
    apply Nat.lt_of_not_ge;intro smaller
    have := path.wrap (by omega)
    omega
  have left := path.low
  have right := path.high
  have bottom : L+w+1≤V 0 := by
    by_cases hard : f=c.atIndex i+1
    · have := path.tight hard;omega
    omega
  have len := signed_period power (by omega) low
  have budget := signed_time power high low.pos
  exact path.blocked eq bound size bottom (by omega) (by omega)

theorem Prices.impossible (price : Prices c L G) : False := by
  obtain ⟨k,w,y,high,pos,_,bound,small,low,eq,pair⟩ := price.decomposition
  rcases pair with same|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst y
    exact price.signed eq high small low (by omega)
  · exact price.one_three high eq low
  exact price.three_one high eq low

end Classification.General.Radix

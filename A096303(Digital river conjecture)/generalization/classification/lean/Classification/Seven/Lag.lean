import Classification.Seven.LagScan

namespace Classification.Seven

variable {i x n y : Nat}

theorem lagSmall (hn : 4≤n) (low : x≤120) (p : Lag i x (7^n) y) : y≤120 := by
  by_cases eq : n=4
  · subst n;exact lagShort low p
  have g : 7≤7^(n-4) := R.pow_mono (by omega : 1≤n-4)
  have blocks := suffix (c:=1) (d:=0) (B:=0) (q:=1) (n:=4) (m:=n)
    (by decide) hn (by omega) (by intro;omega) (by
      intro t ht _
      have := R.s_pos t ht
      rw [R.s_zero];omega) weak
  rw [Nat.one_mul,show 7^4=2401 by decide] at blocks
  have large : 16807≤7^n := R.pow_mono (by omega : 5≤n)
  by_cases late : 2401≤i
  · have h := (blocks late (by omega) (by omega) p.tag p.track).2 (by omega);omega
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤2401) (by omega)
  have := lagShort low l
  have h := (blocks (Nat.le_refl _) (by omega) (by omega) r.tag r.track).2 (by omega)
  omega

/-- Choose the time for which the initial gap alone prevents a
    crossing. Above the pivot the subsequent blocks have cost at
    least two. -/
private theorem lagFloor {m : Nat} (hm : 15≤m) :
    ∃ L H V, 1≤L ∧ L≤m ∧ 6*(m+1)≤H ∧ V≤7^(m+1) ∧
      2*(6*(m+1)+1)*7^L<7^m ∧ ∀ d, Bound 0 d (7^L) H V H := by
  by_cases first : m=15
  · subst m;exact ⟨4,120,411,by decide,by decide,by decide,by decide,by decide,weak⟩
  let r := (m+2)/6
  have hr : 3≤r ∧ 6*r≤m+2 ∧ m+2<6*(r+1) := by unfold r;omega
  have fit := heightFit r
  have len : r+(2*height r+1)≤m := by
    by_cases small : r≤4
    · rw [show height r=6 by unfold height;rw [if_pos (by omega : r≤11),if_pos small]]
      omega
    omega
  have room : 2*(6*(m+1)+1)<7^r := by
    by_cases small : r≤4
    · have : 343≤7^r := R.pow_mono hr.1
      omega
    have : 300*r+600<7^r := Reverse.growth R _ (by omega)
    omega
  have pos : 0<7^(2*height r+1) := R.pow_pos _
  have cost := Nat.mul_lt_mul_of_pos_right room pos
  rw [← Nat.pow_add] at cost
  exact ⟨2*height r+1,7^r,2*7^(height r),by omega,by omega,by omega,
    Nat.le_of_lt (R.double (by omega : height r<m+1)),
    Nat.lt_of_lt_of_le cost (R.pow_mono len),longFloor (by omega) (Nat.le_refl _)⟩

private theorem lagCost {m t : Nat} (lo : 7^m<t) (hi : t<7*7^m) : 2≤R.s t := by
  have div : t/7^m<7 := (Nat.div_lt_iff_lt_mul (R.pow_pos m)).mpr hi
  have split : R.s t=R.s (t/7^m)+R.s (t%7^m) := R.splitDigit t m
  rw [R.small _ div] at split
  have low : 1≤t/7^m := (Nat.le_div_iff_mul_le (show 0<7^m from R.pow_pos m)).mpr
    (by rw [Nat.one_mul];omega)
  by_cases high : 2≤t/7^m
  · omega
  have eq := Nat.div_add_mod t (7^m)
  rw [show t/7^m=1 by omega,Nat.mul_one] at eq
  have := R.s_pos (t%7^m) (by omega)
  omega

private theorem afterLag {m : Nat} (hm : 15≤m) (start : 7^(m+1)≤i)
    (gap : 2*x≤13*7^m) (path : Lag i x (7^(m+2)) y) : 2*y≤7^(m+2) := by
  obtain ⟨L,H,V,positive,len,floor,lim,room,rule⟩ := lagFloor hm
  let q := 7^(m+1-L)+1
  have scale : 7^(m+1)=7*7^m := Nat.pow_succ'
  have last : 7^(m+2)=7*7^(m+1) := Nat.pow_succ'
  have wide : 7^(m+2-L)=7*7^(m+1-L) := by
    rw [← Nat.pow_succ',show (m+1-L).succ=m+2-L by omega]
  have size : 0<7^(m+1-L) := R.pow_pos _
  have pos : 0<7^m := R.pow_pos _
  have cut : q*7^L=7^(m+1)+7^L := by
    unfold q
    rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have tail := suffix (c:=1) (d:=0) (B:=7^(m+1)) (q:=q) positive
    (by omega : L≤m+2) (by unfold q;omega)
    (by intro z below;have : R.s z≤6*(m+1) := R.lowDigits _ _ below;omega)
    (by
      intro t lo hi
      rw [wide] at hi
      have := lagCost lo hi
      rw [show R.s (7^(m+1))=1 from R.powSum _];omega) rule
  have below : y≤7^(m+1)+V := by
    apply peak (by omega) (Nat.le_refl _) path.tag path.track _ tail
    intro t v p early
    have : 0<7^L := R.pow_pos _
    have budget := Nat.mul_le_mul_left (6*(m+1)+1) (by omega : t-i≤7^L)
    rw [Nat.mul_assoc 2] at room
    exact Nat.le_of_lt (waitBelow (by omega) p)
  omega

theorem half {n i x y : Nat} (hn : 4≤n) (low : x≤6*n+24) (p : Lag i x (7^n) y) :
    2*y≤7^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n≤16
    · have t := lagSmall hn (by omega) p
      have : 2401≤7^n := R.pow_mono hn
      omega
    let m := n-2
    have eq : n=m+2 := by unfold m;omega
    have big : 300*m+600<7^m := Reverse.growth R _ (by omega)
    have a : ∃ t v, 7^(m+1)≤t ∧ 2*v≤13*7^m ∧ Lag t v (7^n) y := by
      by_cases late : 7^(m+1)≤i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 7^(m+1)<7^n := R.powStrict (by omega : m+1<n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤7^(m+1)) lt
      have t := lastSeventh (by omega : 4≤m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      exact ⟨_,z,Nat.le_refl _,t,r⟩
    obtain ⟨t,v,lo,gap,q⟩ := a
    rw [eq] at q ⊢
    exact afterLag (by omega) lo gap q

end Classification.Seven

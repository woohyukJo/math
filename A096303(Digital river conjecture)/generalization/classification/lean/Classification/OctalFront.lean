import Classification.OctalNoMiddle

namespace Classification.Octal.Front
open Clock Ascend GateBound

variable {h a u i x : Nat}

/-- The first tentative output is P+H+a+1-F(u). If it misses P,
    its deficit is at most H/4 and one more step suffices. -/
theorem small (hh : 64≤h) (ha : a=1 ∨ a=2) (s : Setup O h (a+2) u)
    (near : 8*u≤9*(7*h)) : ∃ i≤1, RepeatAt h (a+2) u i := by
  have room : 2*(7*h+(a+2))≤8^h := twice O s
  let w := 8^h-1-u
  have p : Run O h (a+2) u 0 0 w := by
    rw [show (w:Int)=((8^h:Nat):Int)-1-u by unfold w;omega]
    exact .init
  have dig : O.s w+O.s u=7*h := O.complement h u (by change u<8^h;omega)
  have cheap : 8*O.s u≤7*h := smallDigits O h u (by omega) (by change u≤2*(7*h);omega)
  let v := trial O h (a+2) 0 w
  have eq : v=((8^h:Nat):Int)+(7*h:Nat)+a+1-u-O.s u := by
    unfold v
    rw [trial,if_pos (by omega),Int.toNat_ofNat,O.s_zero]
    unfold w at *;omega
  by_cases done : (8^h:Nat)≤v
  · exact ⟨0,by decide,0,w,p,done⟩
  have ok := (safe O s.large (fits O s) s.init p (by change 0<8^h;omega)).1
  have q : Run O h (a+2) u 1 0 v := .advance p ok (by change v<((8^h:Nat):Int);omega)
  let r := 8^h-1-v.toNat
  have low : 0≤v := by omega
  have high : 4*r+12≤7*h := by unfold r;omega
  have weight : 8*O.s r≤7*h := smallDigits O h r (by omega) (by change r≤2*(7*h);omega)
  have comp : O.s r+O.s v.toNat=7*h := O.complement h v.toNat (by change v.toNat<8^h;omega)
  refine ⟨1,by decide,0,v,q,?_⟩
  rw [trial,if_pos low,show O.s 1=1 from O.small _ O.nontriv]
  omega

theorem fiveSum (k : Nat) : O.s (5*8^k)=5 := by
  have g : O.s (5*8^k+0)=O.s 5+O.s 0 := O.prefixSum _ k _ (O.pow_pos _)
  simpa only [Nat.add_zero,O.s_zero,show O.s 5=5 from O.small 5 (by decide)] using g

theorem fivePrefix {k t : Nat} (lt : t<3*8^k) :
    O.s (5*8^k+t)=O.s (5*8^k)+O.s t := by
  have split : O.s t=O.s (t/8^k)+O.s (t%8^k) := O.splitDigit t k
  have q : t/8^k<3 := (Nat.div_lt_iff_lt_mul (O.pow_pos k)).mpr lt
  have low := Nat.mod_lt t (O.pow_pos k)
  have g : O.s ((t/8^k+5)*8^k+t%8^k)=O.s (t/8^k+5)+O.s (t%8^k) :=
    O.prefixSum _ k _ low
  have id : (t/8^k+5)*8^k+t%8^k=5*8^k+t := by
    rw [Nat.add_mul,Nat.mul_comm (t/8^k),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
  rw [id,O.small (t/8^k+5) (by change _<8;omega)] at g
  rw [split,g,O.small (t/8^k) (by change _<8;omega),fiveSum]
  omega

theorem beforeFive (k : Nat) : O.s (5*8^k-1)=7*k+4 := by
  have s : 0<8^k := O.pow_pos _
  have g : O.s (4*8^k+(8^k-1))=O.s 4+O.s (8^k-1) :=
    O.prefixSum 4 k _ (by change _<8^k;omega)
  have t : O.s (8^k-1-0)+O.s 0=7*k := O.complement k 0 s
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at t
  rw [show 5*8^k-1=4*8^k+(8^k-1) by omega,g,t,show O.s 4=4 from O.small 4 (by decide)]
  omega

/-- Near 5Q the first three increments each gain at least 6h-2
    while the comparison is still below 5Q. -/
theorem approachFive (hh : 64≤h) (near : 5*8^(h-1)≤x+14*h+1) :
    ∃ i z, i≤3 ∧ 5*8^(h-1)≤z ∧ Path 3 0 x i z := by
  let Q := 8^(h-1)
  have big : 300*(h-1)+600<Q := Reverse.growth O _ (by omega)
  suffices go : ∀ n i z, i+n=3 → 5*Q≤z+14*h+1 → 5*Q≤z+n*(6*h-2) →
      ∃ j y, j≤3 ∧ 5*Q≤y ∧ Path 3 i z j y from
    go 3 0 x rfl near (by change 5*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 5*Q≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 5*Q-1-z
    have hr : r≤14*h := by unfold r;omega
    have d := Speed.shortDigits hh (by omega : r≤49*h)
    have e := leftDigits (m:=h-1) (Nat.dvd_mul_left Q 5)
      (by omega : 0<5*Q) (show r<Q by omega)
    rw [show 5*Q-1-r=z by unfold r;omega] at e
    have : O.s (5*Q-1)=7*(h-1)+4 := beforeFive _
    have : O.s i=i := O.small i (by change i<8;omega)
    let w := z+O.s z+3-O.s i
    have eq : w+O.s i=z+O.s z+3 := by unfold w;omega
    have : z+(6*h-2)≤w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

theorem fastThree (hh : 64≤h) (near : 5*8^(h-1)≤x+14*h+1) :
    ∃ j y, j≤8^(h-1) ∧ 8^h≤y ∧ Path 3 0 x j y := by
  let Q := 8^(h-1)
  obtain ⟨i,z,time,high,p⟩ := approachFive hh near
  obtain ⟨j,y,lim,top,t⟩ := Speed.speedEight (by decide : 8≤8)
    (show 3≤h-1 by omega) (by omega : i≤9) (z-5*Q)
  have e : 8+O.s 0=3+O.s (5*Q) := by rw [O.s_zero];have : O.s (5*Q)=5 := fiveSum _;omega
  have localPos (v : Nat) (hv : v<3*Q) : O.s (5*Q+v)=O.s (5*Q)+O.s v :=
    fivePrefix hv
  obtain ⟨l,v,stop,reached,r⟩ := Speed.translate e
    (by intro u _;simp only [Nat.zero_add,O.s_zero]) localPos t lim
    (by change 8*Q≤y at top;omega)
  rw [Nat.zero_add,Nat.add_sub_of_le high] at r
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  exact ⟨l,v,by omega,by omega,p.trans r⟩

private theorem stopAtFirst {j y r : Nat} (s : Setup O h 3 u) (run : Run O h 3 u i r x)
    (path : Path 3 i x j y) (time : j≤8^h) (high : 8^h≤y) :
    ∃ k<j, RepeatAt h 3 u k := by
  induction path with
  | refl i x =>
    have : (x:Int)<((8^h:Nat):Int) := runHigh O (fits O s) run
    omega
  | @step i x z j y eq rest ih =>
    have := rest.order
    have e : trial O h 3 i x=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    by_cases hit : 8^h≤z
    · exact ⟨i,by omega,r,x,run,by rw [e];omega⟩
    have ok := (safe O s.large (fits O s) s.init run (by change i<8^h;omega)).1
    have next : Run O h 3 u (i+1) r z := by
      rw [← e]
      exact .advance run ok (by change _<((8^h:Nat):Int);rw [e];omega)
    obtain ⟨k,g,a⟩ := ih next time high
    exact ⟨k,by omega,a⟩

/-- The initial comparison from a left input has a repeat strictly
    before row Q. No phase hypothesis is needed for this conclusion. -/
theorem large (hh : 64≤h) (s : Setup O h 3 u) (near : u≤3*8^(h-1)+14*h) :
    ∃ i<8^(h-1), RepeatAt h 3 u i := by
  have big : 300*(h-1)+600<8^(h-1) := Reverse.growth O _ (by omega)
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  let x := 8^h-1-u
  have initial : Run O h 3 u 0 0 x := by
    rw [show (x:Int)=((8^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨j,y,lim,top,p⟩ := fastThree hh (show 5*8^(h-1)≤x+14*h+1 by unfold x;omega)
  obtain ⟨k,early,r⟩ := stopAtFirst s initial p (by omega) top
  exact ⟨k,by omega,r⟩

end Classification.Octal.Front

import Classification.Decimal.Gate.Wide

namespace Classification.Decimal.GateBound
open Clock Envelope Ascend

variable {h c u i j k r x y : Nat} {w z : Int}

/-- At fixed physical time the assigned row and the repeat count
    are determined, along with the signed distance. -/
theorem runUnique (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r=j+k) : i=j ∧ r=k ∧ w=z := by
  induction p generalizing j k z with
  | init =>
    cases q with
    | init => exact ⟨rfl,rfl,rfl⟩
    | advance => omega
    | repeatRow => omega
  | advance _ _ lt ih =>
    cases q with
    | init => omega
    | advance past _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      exact ⟨rfl,rfl,rfl⟩
    | repeatRow past _ high =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      omega
  | repeatRow _ _ high ih =>
    cases q with
    | init => omega
    | advance past _ lt =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      omega
    | repeatRow past _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      exact ⟨rfl,rfl,rfl⟩

theorem runOrder (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r≤j+k) : i≤j ∧ r≤k := by
  induction q with
  | init => omega
  | advance past ok small ih =>
    rcases Nat.eq_or_lt_of_le time with eq|lt
    · obtain ⟨e,f,_⟩ := runUnique p (.advance past ok small) eq
      omega
    have := ih (by omega)
    omega
  | repeatRow past ok big ih =>
    rcases Nat.eq_or_lt_of_le time with eq|lt
    · obtain ⟨e,f,_⟩ := runUnique p (.repeatRow past ok big) eq
      omega
    have := ih (by omega)
    omega

private theorem splitSix (m : Nat) (z : Nat) (lt : z<4*10^m) :
    D.s (6*10^m+z)=6+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0<10^m := D.pow_pos _
  have high : q<4 := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have lo : r<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r=z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((6+q)*10^m+r)=D.s (6+q)+D.s r := D.prefixSum _ _ _ lo
  have b : D.s (q*10^m+r)=D.s q+D.s r := D.prefixSum _ _ _ lo
  rw [← eq,← Nat.add_assoc,← Nat.add_mul,a,b,D.small q (by change q<10;omega),
    D.small (6+q) (by change 6+q<10;omega),Nat.add_assoc]

theorem approachSix (hh : 64≤h) (c : Nat) (near : 6*10^(h-1)≤x+81*h+1) :
    ∃ i z, i≤11 ∧ 6*10^(h-1)≤z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600<Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n=11 → 6*Q≤z+81*h+1 → 6*Q≤z+n*(8*h-13) →
      ∃ j y, j≤11 ∧ 6*Q≤y ∧ Path c i z j y from go 11 0 x rfl near (by change 6*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 6*Q≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 6*Q-1-z
    have hr : r≤81*h := by unfold r;omega
    have d := Speed.shortDigits hh hr
    have e := Ascend.leftDigits (m:=h-1) (Nat.dvd_mul_left Q 6)
      (by omega : 0<6*Q) (show r<Q by omega)
    rw [show 6*Q-1-r=z by unfold r;omega] at e
    have : D.s (6*Q-1)=9*(h-1)+5 := by
      have g : D.s (5*Q+(Q-1))=D.s 5+D.s (Q-1) :=
        D.prefixSum 5 (h-1) _ (by change Q-1<Q;omega)
      have f : D.s (Q-1-0)+D.s 0=9*(h-1) := D.complement _ _ (D.pow_pos _)
      rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at f
      rw [show 6*Q-1=5*Q+(Q-1) by omega,g,f,D.small 5 (by decide),Nat.add_comm]
    have : D.s i≤9 := D.lowInclusive (u:=1) (by decide) (by change i≤10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i=z+D.s z+c := by unfold w;omega
    have : z+(8*h-13)≤w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

/-- Above 6Q, translating the position by 6Q gives coefficient ten
    until the first crossing of the end of the block. -/
theorem firstFour (s : Scene h 2 u) (input : u≤4*10^(h-1)+81*h) :
    ∃ j, j<10^(h-1) ∧ RepeatAt h 4 u j := by
  have hh := s.height
  let Q := 10^(h-1)
  have grow : 300*(h-1)+600<Q := Reverse.growth D _ (by omega)
  let T := 4*10^(h-2)
  have pow : 10^h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have q : Q=10*10^(h-2) := by unfold Q;rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have big : 0<10^(h-2) := D.pow_pos _
  have align : 1000 ∣ T := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 3≤h-2)) 4
  let x := 10^h-1-u
  have near : 6*Q≤x+81*h+1 := by change u≤4*Q+81*h at input;unfold x;omega
  have run : Run D h 4 u 0 0 x := by
    change u≤4*Q+81*h at input
    rw [show (x:Int)=((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨i,b,time,high,pre⟩ := approachSix hh 4 near
  obtain ⟨j,y,lim,top,p⟩ := Speed.ten (by decide : 10≤10) align
    (by unfold T;omega) time (b-6*Q)
  have charge : 10+D.s 0=4+D.s (6*Q) := by
    have e := splitSix (h-1) 0 (by have : 0<Q := D.pow_pos _;change 0<4*Q;omega)
    rw [Nat.add_zero] at e
    unfold Q;omega
  have sep (z : Nat) (lt : z<4*Q) : D.s (6*Q+z)=D.s (6*Q)+D.s z := by
    rw [splitSix (h-1) z lt]
    rw [D.s_zero] at charge
    omega
  obtain ⟨l,v,hlim,up,path⟩ := Speed.translate charge (by intro;intro;rw [Nat.zero_add,D.s_zero,Nat.zero_add])
    sep p lim (by unfold T at top;omega)
  rw [Nat.add_sub_of_le high,Nat.zero_add] at path
  have small : T<Q := by unfold T;omega
  obtain ⟨k,_,lt,_,_,rep⟩ := truncate s run (pre.trans path) (by omega) (by omega)
  exact ⟨k,by omega,rep⟩

/-- After a repeat, or at any time for a right-hand input, the
    current nonnegative portion starts within the delay allowance. -/
private theorem modestFour (s : Scene h 2 u) (run : Run D h 4 u i r w)
    (small : 0<r ∨ 10^h≤u+10^(h/2)) (pos : 0≤w) :
    ∃ k x, x≤10^(h/2) ∧ Tagged 4 0 k x ∧ Track 4 0 k x i w.toNat := by
  have room := (size h s.height).2.2.2.1
  induction run with
  | init =>
    have p : Run D h 4 u 0 0 ((10^h:Nat)-1-(u:Int)) := .init
    change 0≤((10^h:Nat)-1-(u:Int)) at pos
    refine ⟨_,_,?_,runTag s p pos,.start⟩
    omega
  | @repeatRow t r z past ok big _ =>
    have b : trial D h 4 t z-(10^h:Nat)<((9*h+4:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok big).2.2.1
    refine ⟨_,_,?_,runTag s (.repeatRow past ok big) pos,.start⟩
    change (trial D h 4 t z-(10^h:Nat)).toNat≤_
    omega
  | @advance t r z past ok lt ih =>
    let y := trial D h 4 t z
    change 0≤y at pos
    by_cases nonneg : 0≤z
    · obtain ⟨k,x,hx,tag,p⟩ := ih small nonneg
      have eq : y=z+D.s z.toNat+(4:Nat)-D.s t := by unfold y;rw [trial,if_pos nonneg]
      refine ⟨k,x,hx,tag,.step p ?_ ?_⟩
      · change y.toNat+D.s t+0≤_;omega
      change Envelope.phase 4 0 (t+1) y.toNat=_
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    have eq : y=z+(9*h:Nat)+(4:Nat)-D.s (-1-z).toNat-D.s (t+1) := by
      unfold y;rw [trial,if_neg nonneg];rfl
    exact ⟨t+1,y.toNat,by omega,runTag s (.advance past ok lt) pos,.start⟩

theorem quietFour {h u : Nat} (s : Scene h 2 u)
    (wait : Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2))
    (input : u≤4*10^(h-1)+81*h ∨ 10^h≤u+10^(h/2)) :
    ∀ i, 10^(h-1)≤i → i<late h 2 → ¬ RepeatAt h 4 u i := by
  intro i lo hi rep
  obtain ⟨r,z,run,high⟩ := rep
  have hh := s.height
  have lim : late h 2≤10^h := by
    have e : 10^8*10^(h-8)=10^h := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤h)]
    unfold late
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2*10^7+1≤10^8)) (Nat.le_of_eq e)
  have small : 0<r ∨ 10^h≤u+10^(h/2) := by
    rcases input with early|right
    · obtain ⟨j,hj,hit⟩ := firstFour s early
      obtain ⟨n,x,_,p⟩ := reset s hit (by omega)
      rcases Nat.le_total (j+(n+1)) (i+r) with before|after
      · have := runOrder p run before
        omega
      have := runOrder run p after
      omega
    exact .inr right
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run (by change i<10^h;omega)).1
  have pos := (repeatSmall D (fits D s.setup) ok high).1
  obtain ⟨k,x,hx,tag,p⟩ := modestFour s run small pos
  let b := trial D h 4 i z
  have eq : b=z+D.s z.toNat+(4:Nat)-D.s i := by unfold b;rw [trial,if_pos pos]
  change ((10^h:Nat):Int)≤b at high
  have q : Track 4 0 k x (i+1) b.toNat := by
    apply Track.step p (by omega)
    have := residue z.toNat
    have := residue i
    unfold Envelope.phase;omega
  have := wait hi hx tag q
  omega

end Classification.Decimal.GateBound

import ZeroCycle.Short.Boost
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

structure Back (H U N A c : Nat) (g : Nat → Nat) : Prop where
  last : g N=A
  low : ∀ i≤N, H≤g i
  high : ∀ i≤N, g i≤U
  step : ∀ i<N, ∀ x≤g (i+1), R.EqD x ((i:Int)-c-1) → R.F x+c≤g i+R.s i

theorem back {H U N A c : Nat} (l : H≤A) (sm : U<b^4) (hn : N<b^4) (hc : c≤1)
    (w : Walk (rstep D H c N) U 0 N A U) : ∃ g, R.Back H U N A c g := by
  obtain ⟨f,p,_,u,a⟩ := w
  let g := fun i => f (N-i)
  refine ⟨g,by unfold g;rw [Nat.sub_self,p],?_,fun i _ => u _ (by omega) (by omega),?_⟩
  · intro i hi
    unfold g
    by_cases e : i=N
    · rw [e,Nat.sub_self,p];omega
    have t := a (N-i-1) (by omega) (by omega)
    rw [show N-i-1+1=N-i by omega] at t
    dsimp only [rstep] at t
    omega
  intro i hi x hx ph
  have h := a (N-(i+1)) (by omega) (by omega)
  dsimp only [rstep] at h
  rw [show N-(i+1)+1=N-i by omega,show N-1-(N-(i+1))=i by omega,
    ← R.base,R.ds_eq i (by omega)] at h
  have t : R.EqD x ((i+D-c-1:Nat):Int) := by
    obtain ⟨m,e⟩ := ph
    have := R.low
    exact ⟨m-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
  have := R.upper_ok t hx (Nat.lt_of_le_of_lt (u _ (by omega) (by omega)) sm)
  unfold g at *
  omega

theorem makeRev {H U n A : Nat} (l : H≤A) (sm : ∀ x≤A,R.s x≤D*n) (h : A≤U) (hi : U<b^4) (hn : b^n<b^4)
    (z : Walk (rstep D H 0 (b^n)) A 0 (b^n) A A)
    (w : Walk (rstep D H 1 (b^n)) U 0 (b^n) A U) : R.Rev 1 H U true := by
  obtain ⟨g,t⟩ := R.back l (by omega) hn (by decide) z
  obtain ⟨a,p⟩ := R.back l hi hn (by decide) w
  intro c hc
  let N := b^n
  have pos : 0<N := R.pow_pos n
  let offset := fun i => ((R.s (i/N):Int)-c).toNat
  let f := fun i => if (R.s (i/N):Int)<c then a (i%N)
                     else if i%N+offset i<N then g (i%N+offset i) else A
  have limits (i : Nat) : H≤f i ∧ f i≤U ∧ (c≤(R.s (i/N):Int) → f i≤A) := by
    have r := Nat.mod_lt i pos
    have u := p.high _ (Nat.le_of_lt r)
    have v := p.low _ (Nat.le_of_lt r)
    unfold f
    split
    · omega
    split
    next q =>
      have := t.high _ (Nat.le_of_lt q)
      have := t.low _ (Nat.le_of_lt q)
      omega
    omega
  refine ⟨f,fun i => ⟨(limits i).1,(limits i).2.1,?_⟩⟩
  intro x hx ready
  obtain ⟨m,e⟩ := ready rfl
  have r := Nat.mod_lt i pos
  have cst : R.s i=R.s (i/N)+R.s (i%N) := R.splitDigit i n
  obtain ⟨v,q⟩ := R.splitPhase i n
  change (i:Int)=((R.s (i/N):Int)+(i%N:Nat))+_ at q
  have wrap (h : i%N+1=N) : x≤A := by
    have pp : 1≤(i+1)/N := (Nat.le_div_iff_mul_le pos).mpr (by
      have := Nat.mod_le i N;omega)
    exact Nat.le_trans hx ((limits _).2.2 (by have := R.s_pos _ pp;omega))
  have more (h : i%N+1<N) : (i+1)/N=i/N ∧ (i+1)%N=i%N+1 := by
    have z := Nat.div_add_mod i N
    have m := Nat.div_add_mod (i+1) N
    rw [← Nat.mod_add_mod i N 1,Nat.mod_eq_of_lt h] at m
    exact ⟨Nat.mul_left_cancel pos (by omega),by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt h]⟩
  by_cases one : (R.s (i/N):Int)<c
  · have u : x≤a (i%N+1) := by
      by_cases last : i%N+1=N
      · rw [last,p.last];exact wrap last
      obtain ⟨f1,f2⟩ := more (by omega)
      unfold f at hx
      rwa [f1,f2,if_pos one] at hx
    have z := p.step _ r x u ⟨v+m,by rw [Int.mul_add];omega⟩
    unfold f
    rw [if_pos one]
    omega
  have nn : c≤(R.s (i/N):Int) := by omega
  have off : (offset i:Int)=R.s (i/N)-c := by unfold offset;omega
  have lim : x≤A := by
    by_cases last : i%N+1=N
    · exact wrap last
    have t := (more (by omega)).1
    exact Nat.le_trans hx ((limits _).2.2 (by rw [t];omega))
  unfold f
  rw [if_neg one]
  split
  next short =>
    have u : x≤g (i%N+offset i+1) := by
      by_cases last : i%N+offset i+1=N
      · rw [last,t.last];exact lim
      obtain ⟨f1,f2⟩ := more (by omega)
      have e : offset (i+1)=offset i := by unfold offset;rw [f1]
      unfold f at hx
      rw [f1,f2,e,if_neg one,if_pos (by omega : i%N+1+offset i<N),
        show i%N+1+offset i=i%N+offset i+1 by omega] at hx
      exact hx
    have z := t.step _ short x u ⟨v+m,by rw [Int.mul_add];omega⟩
    have := R.addSmall (i%N) (offset i)
    omega
  have k := R.complement n (i%N) r
  have := R.s_self (N-1-i%N)
  change R.s (N-1-i%N)+_=_ at k
  have := sm x lim
  unfold F
  omega
theorem revOne : R.Rev 1 R.M (2*R.M+2*D) true ∧ R.Rev 1 (2*R.M) (2*R.B) true := by
  have t := (checked D R.low R.maxD).2
  simp only [rcheck,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold ZeroCycle.Short.B at t
  rw [← R.base] at t
  obtain ⟨⟨⟨a,c⟩,e⟩,g⟩ := t
  have l := R.squareLarge
  have s := R.Blarge
  have u := R.Llarge
  have := R.low
  constructor
  · refine R.makeRev (n:=2) (A:=R.M+4*D-3) (by omega) ?_ (by omega) (by omega)
      (by change R.M<_;omega) ?_ ?_
    · intro x hx
      by_cases low : x<R.M
      · exact R.lowDigits 2 x low
      have f := R.prefixSum 1 2 (x-R.M) (by change _<R.M;omega)
      change R.s (1*R.M+_)=_ at f
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at f
      have g := R.s_div (x-R.M)
      have := R.base
      have := Nat.mod_lt (x-R.M) R.pos
      have t := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-R.M<4*b)
      rw [R.small ((x-R.M)/b) (by omega)] at g
      omega
    · exact scan_ok a (by omega) (Nat.zero_add _)
    exact scan_ok c (by omega) (Nat.zero_add _)
  apply R.makeRev (n:=3) (A:=4*R.M) (by omega) (by intro x hx;exact R.lowDigits 3 x (by change _<R.B;omega))
    (by omega) (by omega) (by change R.B<_;omega)
  · exact scan_ok e (by omega) (Nat.zero_add _)
  exact scan_ok g (by omega) (Nat.zero_add _)

end ZeroCycle.Short.Radix

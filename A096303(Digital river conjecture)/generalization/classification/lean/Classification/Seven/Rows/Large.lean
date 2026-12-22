import Classification.Seven.Rows.Follow

namespace Classification.Seven.Rows

/-- Just below a leading digit, the complement is at most 48h.
    Its small digit sum leaves enough gain for the two start lengths. -/
private theorem approachLevel {h c q x : Nat} (hh : 10000≤h)
    (pair : (c=2 ∧ q=6) ∨ (c=3 ∧ q=4))
    (low : q*7^(h-1)≤x+(if c=2 then 48*h+1 else 7*h+1)) :
    ∃ t z, t≤(if c=2 then 10 else 2) ∧ q*7^(h-1)≤z ∧ Path c 0 x t z := by
  let B := q*7^(h-1)
  let N := if c=2 then 10 else 2
  let gain := 5*h-15
  have wide : 300*(h-1)+600<7^(h-1) := Reverse.growth R _ (by omega)
  have height : R.s (B-1)=q-1+6*(h-1) := by
    have split : B=(q-1)*7^(h-1)+7^(h-1) := by
      rw [← Nat.succ_mul,show (q-1).succ=q by omega]
    have whole : R.s (7^(h-1)-1-0)+R.s 0=6*(h-1) := R.complement (h-1) 0 (R.pow_pos _)
    rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at whole
    have d : R.s ((q-1)*7^(h-1)+(7^(h-1)-1))=R.s (q-1)+R.s (7^(h-1)-1) :=
      R.prefixSum _ (h-1) _ (by change _<7^(h-1);omega)
    rw [split,Nat.add_sub_assoc (by omega : 1≤7^(h-1)),d,whole,R.small (q-1) (by change _<7;omega)]
  have enough : B≤x+N*gain := by
    unfold B N gain
    split at low <;> split <;> omega
  have close : B≤x+48*h+1 := by unfold B;split at low <;> omega
  have lim : N≤10 := by unfold N;split <;> omega
  suffices go : ∀ n i z, i+n=N → B≤z+48*h+1 → B≤z+n*gain →
      ∃ t w, t≤N ∧ B≤w ∧ Path c i z t w from
    go N 0 x (by omega) close enough
  intro n
  induction n with
  | zero =>
    intro i z time _ high
    rw [Nat.zero_mul] at high
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time near high
    by_cases hit : B≤z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    have d := R.subadd z (B-1-z)
    rw [Nat.add_sub_of_le (by omega : z≤B-1)] at d
    have small : R.s (B-1-z)≤h := by
      have : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
      have : R.s (B-1-z)≤6*(h/6) := R.lowDigits (h/6) _ (by change _<7^(h/6);omega)
      omega
    have cost : R.s i≤6 := by
      have e : R.s i=R.s (i/7)+i%7 := R.s_div _
      rw [R.small (i/7) (by change i/7<7;omega)] at e
      omega
    let y := z+R.s z+c-R.s i
    have eq : y+R.s i=z+R.s z+c := by unfold y;omega
    have : z+gain≤y := by unfold gain;omega
    rw [Nat.succ_mul n gain] at high
    obtain ⟨t,w,stop,top,p⟩ := ih (i+1) y (by omega) (by omega) (by omega)
    exact ⟨t,w,stop,top,.step eq p⟩

/-- Above 6Q or 4Q, the local coefficient is respectively eight or
    seven. No prefix carry is possible before the local target. -/
theorem largeEntry {h c : Nat} {v : Nat → Int} (g : Flow h c v) («case» : c=2 ∨ c=3)
    (low : (((if c=2 then 6 else 4)*7^(h-1):Nat):Int)≤
      v 0+((if c=2 then 48*h+1 else 7*h+1:Nat):Int)) :
    ∃ i, i<(if c=2 then 7^(h-2) else 7^(h-1)) ∧ Repeat h c i (v i) := by
  let q := if c=2 then 6 else 4
  let Q := 7^(h-1)
  let T := (7-q)*7^(h-2)
  have hh := g.big
  have pair : (c=2 ∧ q=6) ∨ (c=3 ∧ q=4) := by unfold q;split <;> omega
  have size : 300*(h-2)+600<7^(h-2) := Reverse.growth R _ (by omega)
  have shift : Q=7*7^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have pow : 7^h=7*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have top : Q≤q*Q := Nat.le_mul_of_pos_left _ (by omega)
  change ((q*Q:Nat):Int)≤v 0+((if c=2 then 48*h+1 else 7*h+1:Nat):Int) at low
  have pos : 0≤v 0 := by split at low <;> omega
  let x := (v 0).toNat
  have eq : v 0=(x:Int) := (Int.toNat_of_nonneg pos).symm
  have tag : Tagged c 0 0 x := (g.code 0 (Nat.zero_le _)).tag pos
  obtain ⟨i,z,time,high,p⟩ := approachLevel (x:=x) hh pair
    (by change q*Q≤_;split at low <;> split <;> omega)
  have balance : c+R.s (q*Q)=(c+q)+R.s 0 := by
    unfold Q;rw [Early.scaled,R.small q (by change _<7;omega),R.s_zero,Nat.add_zero]
  have ph : Tagged (c+q) 0 i (z-q*Q) :=
    Early.tagLift balance (by rw [Nat.zero_add,Nat.add_sub_of_le high];exact p.tag tag)
  have div : 49 ∣ T := Early.div49 _ (by omega)
  have bounds : 49<T ∧ T≤(if c=2 then 7^(h-2) else Q) := by
    unfold T
    rcases pair with ⟨rfl,hq⟩|⟨rfl,hq⟩ <;> rw [hq] <;> split <;> omega
  obtain ⟨j,y,lim,hit,r⟩ := Fast.high (by omega) div (by omega)
    (by split at time <;> omega) (by omega) ph
  have clean : Early.clean q (7-q)=true := by
    rcases pair with ⟨_,hq⟩|⟨_,hq⟩ <;> rw [hq] <;> decide
  have goal : (7-q)*7^(h-1)≤y := by
    unfold T at hit
    change (7-q)*Q≤y
    rw [shift,Nat.mul_left_comm];exact hit
  obtain ⟨l,w,stop,up,path⟩ := Early.lift
    (by intro t _;rw [Nat.zero_add,R.s_zero,Nat.zero_add])
    (fun _ ht => Early.splitPrefix (h-1) clean ht) balance lim goal r
  rw [Nat.zero_add,Nat.add_sub_of_le high] at path
  rw [Nat.zero_add] at stop
  change q*Q+(7-q)*Q≤w at up
  rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : q≤7),← pow] at up
  have endAt : l≤7^h := by split at bounds <;> omega
  obtain ⟨t,_,lt,rep⟩ := forced g eq endAt up (p.trans path)
  exact ⟨t,Nat.lt_of_lt_of_le lt (Nat.le_trans stop bounds.2),rep⟩

end Classification.Seven.Rows

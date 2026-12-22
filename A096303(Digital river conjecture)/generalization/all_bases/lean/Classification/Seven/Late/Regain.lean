import Classification.Seven.Late.Defs
import Classification.Seven.After

namespace Classification.Seven.Late

variable {m i x : Nat}

private theorem preceding (m : Nat) : R.s (6*7^m-1)=6*m+5 := by
  have pos : 0<7^m := R.pow_pos _
  have h : R.s (7^m-1-0)+R.s 0=6*m := R.complement m 0 pos
  have f : R.s (5*7^m+(7^m-1))=R.s 5+R.s (7^m-1) :=
    R.prefixSum _ m _ (by change _<7^m;omega)
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at h
  rw [show 6*7^m-1=5*7^m+(7^m-1) by omega,f,h,R.small 5 (by decide),Nat.add_comm]

/-- Control the shortfall up to the boundary of the clock. Positions
    above the next power already have enough room for a full digit loss. -/
private theorem holdSix (hm : 3≤m) (time : i≤7^(m+1)) (hit : 6*7^m≤x) :
    ∃ y, 6*7^m≤y+1+cap m ∧ Path 2 i x (7^(m+1)) y := by
  obtain ⟨f,g⟩ := control (by omega : 2≤m)
  have room := size (by omega : 2≤m)
  have wide : 7*m≤7^m := by
    have grow : m-1<7^(m-1) := R.grows _
    have eq : 7^m=7*7^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
    omega
  suffices go : ∀ n t v, t+n=7^(m+1) → 6*7^m≤v+1+f n →
      ∃ y, 6*7^m≤y+1+cap m ∧ Path 2 t v (7^(m+1)) y from
    go (7^(m+1)-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t v eq low
    rw [Nat.add_zero] at eq
    subst t
    have := g.bound 0
    exact ⟨v,by omega,.refl _ _⟩
  | succ n ih =>
    intro t v eq low
    have cost : R.s (7^(m+1)-1-n)+R.s n=6*(m+1) :=
      R.complement (m+1) n (by change _<7^(m+1);omega)
    rw [show 7^(m+1)-1-n=t by omega] at cost
    have enough : 6*7^m+R.s t≤v+R.s v+2+1+f n := by
      by_cases top : 6*7^m≤v
      · by_cases far : 7*7^m≤v
        · omega
        have d : R.s (6*7^m+(v-6*7^m))=R.s 6+R.s (v-6*7^m) :=
          R.prefixSum _ m _ (by change _<7^m;omega)
        rw [Nat.add_sub_of_le top,R.small 6 (by decide)] at d
        have := g.fall n
        omega
      have d := R.subadd v (6*7^m-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤6*7^m-1),preceding] at d
      have := g.stay n (6*7^m-1-v) (by omega)
      omega
    have := g.bound n
    let w := v+R.s v+2-R.s t
    have step : w+R.s t=v+R.s v+2 := by unfold w;omega
    obtain ⟨y,b,p⟩ := ih (t+1) w (by omega) (by omega)
    exact ⟨y,b,.step step p⟩

/-- At m=3 each of the first two steps gains at least 14 while
    below the boundary. Otherwise ten steps suffice. -/
private theorem gains (hm : 3≤m) :
    ∃ N G, N≤10 ∧ (m=3 → N≤2) ∧ cap m<N*G ∧
      ∀ t<N, ∀ r≤cap m, R.s t+R.s r+G≤6*m+6 := by
  by_cases tiny : m=3
  · subst m
    refine ⟨2,14,by decide,by decide,by decide,?_⟩
    intro t ht r hr
    change r≤27 at hr
    have split : R.s r=R.s (r/7)+r%7 := R.s_div r
    rw [R.small (r/7) (by change _<7;omega)] at split
    rw [R.small t (by change _<7;omega)]
    omega
  have clock (t : Nat) (ht : t<10) : R.s t≤6 := by
    have e : R.s t=R.s (t/7)+t%7 := R.s_div _
    rw [R.small (t/7) (by change _<7;omega)] at e
    omega
  by_cases short : m≤5
  · have c : cap m=85 := by unfold cap;repeat' first | omega | split
    refine ⟨10,11,by decide,by omega,by omega,?_⟩
    intro t ht r hr
    have := clock t ht
    have d : R.s r=R.s (r/49)+R.s (r%49) := R.splitDigit _ 2
    rw [R.small (r/49) (by change _<7;omega)] at d
    have : R.s (r%49)≤12 := R.lowDigits 2 _ (by change _<49;omega)
    omega
  obtain ⟨S,small,b⟩ := budget (by omega : 6≤m)
  refine ⟨10,6*m-S-6,by decide,by omega,b,?_⟩
  intro t ht r hr
  have := clock t ht
  have := small r hr
  omega

theorem regain {m i x : Nat} (hm : 3≤m) (time : i≤7^(m+1)) (hit : 6*7^m≤x) :
    ∃ j y : Nat, j≤10 ∧ (m=3 → j≤2) ∧ 6*7^m≤y ∧ Path 2 i x (7^(m+1)+j) y := by
  obtain ⟨z,low,p⟩ := holdSix hm time hit
  obtain ⟨N,G,lim,tiny,fit,dec⟩ := gains hm
  have big : 343≤7^m := R.pow_mono hm
  have go : ∀ n t v, t+n=N → 6*7^m≤v+1+cap m → 6*7^m≤v+n*G →
      ∃ j y, j≤N ∧ 6*7^m≤y ∧ Path 2 (7^(m+1)+t) v (7^(m+1)+j) y := by
    intro n
    induction n with
    | zero =>
      intro t v clock _ high
      rw [Nat.zero_mul] at high
      exact ⟨t,v,by omega,by omega,.refl _ _⟩
    | succ n ih =>
      intro t v clock close high
      by_cases done : 6*7^m≤v
      · exact ⟨t,v,by omega,done,.refl _ _⟩
      have deficit := R.subadd v (6*7^m-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤6*7^m-1),preceding] at deficit
      have := dec t (by omega) (6*7^m-1-v) (by omega)
      have cost := rightDigits (Nat.pow_dvd_pow 7 (by omega : m≤m+1)) (by omega : t<7^m)
      rw [show R.s (7^(m+1))=1 from R.powSum _] at cost
      let w := v+R.s v+2-R.s (7^(m+1)+t)
      have step : w+R.s (7^(m+1)+t)=v+R.s v+2 := by unfold w;omega
      rw [Nat.succ_mul n G] at high
      obtain ⟨j,y,stop,up,q⟩ := ih (t+1) w (by omega) (by omega) (by omega)
      exact ⟨j,y,stop,up,.step step q⟩
  obtain ⟨j,y,stop,up,q⟩ := go N 0 z (by omega) low (by omega)
  exact ⟨j,y,by omega,by omega,up,p.trans q⟩

end Classification.Seven.Late

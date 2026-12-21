import Classification.Decimal.Advance
import Classification.Decimal.Long

namespace Classification.Decimal.Ascend

variable {C K c i x j n m V r lo hi : Nat}

theorem ceilingOfRev (N : Nat) (g : D.Rev (-2) K V false) :
    ∃ f, Ceiling K N V f := by
  obtain ⟨f,b⟩ := g (-2) (by decide)
  refine ⟨f,⟨fun t _ => (b t).2.1,fun t _ => ?_,?_⟩⟩
  · have := (b t).1;omega
  intro t _ y hy
  have := (b t).2.2 y hy (by intro;contradiction)
  unfold ZeroCycle.Short.Radix.F at this
  omega

theorem fallFromRev (hc : 2≤c)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1=D.s C+9*m)
    (time : i+1+j=C) (small : j<10^m) (high : C≤x) (digitBound : D.s C≤D.s x)
    (lim : V<10^m) (rev : D.Rev (-2) (9*m) V false)
    (post : ∀ r≤V, Return C c 11 C (C-1-r)) : Return C c 11 i x := by
  have pos : 0<C := by omega
  have sz := Nat.le_of_dvd pos align
  obtain ⟨f,g⟩ := ceilingOfRev (10^m) rev
  exact fall hc (by omega) lim (fun _ h => leftDigits align pos h) g post drop time small high digitBound


variable {p E : Nat}

theorem shortSum (le : x<2*10^p) : D.s x≤9*p+1 := by
  have t : x/10^p<2 := (Nat.div_lt_iff_lt_mul (by exact D.pow_pos p : 0<10^p)).mpr le
  have g : D.s x=D.s (x/10^p)+D.s (x%10^p) := D.splitDigit x p
  have u : D.s (x%10^p)≤9*p := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos p))
  rw [D.small (x/10^p) (by change x/10^p<10;omega)] at g
  omega

private def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n+dig n

theorem elevenSteps (hc : 2≤c) (order : 4≤m)
    (align : 10^m ∣ C) (pos : 0<C) (drop : D.s (C-1)+1=D.s C+9*m)
    (lim : V<10^m) (length : V<2*10^p) (enough : 9*p+10≤9*m)
    (budget : V+46<11*(9*m-9*p)) (le : x≤V) : Return C c 11 C (C-1-x) := by
  have sz := Nat.le_of_dvd pos align
  have bd := boundary (Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 2≤m)) align) pos drop
  let gain := 9*m-9*p
  have delta : 9*p+gain=9*m ∧ 10≤gain := by unfold gain;omega
  suffices g : ∀ n t r : Nat, t+n=11 → r≤V → r+46<cost t+n*gain →
      Return C c 11 (C+t) (C-1-r) from g 11 0 x rfl le (by rw [cost];unfold gain;omega)
  intro n
  induction n with
  | zero =>
    intro t r eq _ lt
    rw [show t=11 by omega,Nat.zero_mul,show cost 11=46 by decide] at lt;omega
  | succ n ih =>
    intro t r eq small left
    rw [Nat.succ_mul] at left
    have h := shortSum (p:=p) (x:=r) (by omega)
    have d := leftDigits align pos (by omega : r<10^m)
    have b := bd.above t (by omega)
    have low : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    let y := C-1-r+D.s (C-1-r)+c-D.s (C+t)
    have step : y+D.s (C+t)=C-1-r+D.s (C-1-r)+c := by unfold y;omega
    by_cases top : C≤y
    · exact ⟨C+t+1,y,by omega,by omega,top,.step step (.refl _ _)⟩
    have dec : C-1-y+gain≤r+D.s t := by omega
    obtain ⟨j,z,prog,time,up,path⟩ := ih (t+1) (C-1-y) (by omega) (by omega)
      (by rw [cost,← digEq t (by omega)];omega)
    rw [show C-1-(C-1-y)=y by omega] at path
    exact ⟨j,z,by omega,time,up,.step step path⟩

theorem profile (hm : 4≤m) :
    ∃ p V, D.Rev (-2) (9*m) V false ∧ V<10^m ∧ V<2*10^p ∧
      9*p+10≤9*m ∧ V+46<11*(9*m-9*p) := by
  have big : 10000≤10^m := D.pow_mono hm
  by_cases sm : m≤11
  · exact ⟨2,148,D.revMono low (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  by_cases mid : m≤22
  · have rev : D.Rev (-2) (9*m) (10^2+224) false := by
      apply D.powPivot (C:=-2) (L:=100) 2
      · change 9*m≤10^2+100;omega
      · decide
      exact medium
    exact ⟨3,324,rev,by omega,by decide,by omega,by omega⟩
  by_cases high : 9*m≤1000
  · exact ⟨3,1287,D.revMono upper (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  obtain ⟨p,V,rev,lim,budget⟩ := longCeiling (9*m) (by omega)
  have : 300*m+600<10^m := Reverse.growth D _ (by omega)
  exact ⟨p,V,rev,by omega,lim,by omega,by omega⟩

theorem largeFall (hc : 2≤c) : LargeFall c := by
  intro m C i x j order align drop time small high digitBound
  obtain ⟨p,V,rev,room,lim,enough,budget⟩ := profile order
  exact fallFromRev hc align drop time small high digitBound room rev
    (fun _ le => elevenSteps hc order align (by omega) drop room lim enough budget le)

theorem alignedLower (base : 2≤c ∧ c≤5) (align : 100 ∣ E) (positive : 0<E)
    (hi : i≤2) (ph : allowed c i x=true) (start : i=2 → 3≤c ∨ 10≤x) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y :=
  lower base (largeFall base.1) align positive hi ph start

theorem fromReady (base : 2≤c ∧ c≤5) (align : 100 ∣ E) (time : i≤E)
    (r : Ready C i x) (ph : allowed c i x=true) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y :=
  attain base (largeFall base.1) align time r ph

end Classification.Decimal.Ascend

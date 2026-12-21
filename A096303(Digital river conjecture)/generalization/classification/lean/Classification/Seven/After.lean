import Classification.Seven.Highest
import Classification.Seven.Local
import Classification.Seven.Small
import Classification.Seven.Reverse
import Classification.Seven.Long

namespace Classification.Seven

variable {c m C i j x y : Nat}

theorem size (hm : 2≤m) : cap m<7^m := by
  have wide : 49≤7^m := R.pow_mono hm
  by_cases small : m≤2
  · unfold cap;repeat' first | omega | split
  by_cases eq : m=3
  · subst m;decide
  have : 2401≤7^m := R.pow_mono (by omega : 4≤m)
  by_cases h : m≤60
  · unfold cap;repeat' first | omega | split
  have : 300*m+600<7^m := Reverse.growth R m (by omega)
  unfold cap;repeat' first | omega | split

theorem control (hm : 2≤m) : ∃ f, Ceiling m f := by
  by_cases early : m≤60
  · exact ReverseWord.small hm early
  obtain ⟨f,g⟩ := largeRev ReverseWord.zero ReverseWord.negative (by omega : 61≤m)
    (-1) (by decide)
  refine ⟨f,fun j => ?_,fun j => ?_,?_⟩
  · have := (g j).2.1
    unfold cap;repeat' first | omega | split
  · have := (g j).1;omega
  intro j x le
  have u := (g j).2.2 x le (by intro e;contradiction)
  unfold ZeroCycle.Short.Radix.F at u
  omega

theorem budget (hm : 6≤m) : ∃ S, (∀ z≤cap m, R.s z≤S) ∧ cap m<10*(6*m-S-6) := by
  by_cases small : m≤16
  · have hi : cap m<343 := by unfold cap;repeat' first | omega | split
    refine ⟨18,fun z h => R.lowDigits 3 z (by change z<343;omega),?_⟩
    unfold cap;repeat' first | omega | split
  by_cases mid : m≤60
  · have hi : cap m<2401 := by unfold cap;repeat' first | omega | split
    refine ⟨24,fun z h => R.lowDigits 4 z (by change z<2401;omega),?_⟩
    unfold cap;repeat' first | omega | split
  have eq : cap m=49*m := by unfold cap;repeat' first | omega | split
  let t := m/10
  have big : 49*m<7^t := by
    have g : 300*(t-1)+600<7^(t-1) := Reverse.growth R _ (by unfold t;omega)
    have e : 7^t=7*7^(t-1) := by rw [← Nat.pow_succ',show (t-1).succ=t by unfold t;omega]
    unfold t at *;omega
  exact ⟨6*t,fun z h => R.lowDigits t z (by change z<7^t;omega),by unfold t;omega⟩

theorem afterLarge (mode : Mode c) (bd : Boundary C m) (big : 6≤m)
    (neg : x<C) (low : C≤x+1+cap m) :
    ∃ j y, C≤j ∧ j≤C+10 ∧ C≤y ∧ Path c C x j y := by
  obtain ⟨S,small,b⟩ := budget big
  let gain := 6*m-S-6
  have sz : 49≤7^m := R.pow_mono bd.order
  have room := size bd.order
  have cost := bd.drop
  have pos := bd.pos
  have hc : 1≤c := by unfold Mode at mode;omega
  suffices go : ∀ n t v, t+n=10 → v<C → C≤v+1+cap m → C≤v+n*gain →
      ∃ j y, C≤j ∧ j≤C+10 ∧ C≤y ∧ Path c (C+t) v j y from
    go 10 0 x rfl neg low (by unfold gain;omega)
  intro n
  induction n with
  | zero => intro t v _ _ _ lim;rw [Nat.zero_mul] at lim;omega
  | succ n ih =>
    intro t v time below start lim
    have d := leftDigits bd.align pos (by omega : C-1-v<7^m)
    rw [show C-1-(C-1-v)=v by omega] at d
    have := small (C-1-v) (by omega)
    have clk := rightDigits bd.align (by omega : t<7^m)
    have : R.s t≤6 := by rw [digEq t (by omega)];unfold dig;omega
    let z := v+R.s v+c-R.s (C+t)
    have le : v+gain≤z := by unfold z gain;omega
    have eq : z+R.s (C+t)=v+R.s v+c := by unfold z;omega
    by_cases done : C≤z
    · exact ⟨C+t+1,z,by omega,by omega,done,.step eq (.refl _ _)⟩
    rw [Nat.succ_mul n] at lim
    obtain ⟨j,y,lo,hi,hit,p⟩ := ih (t+1) z (by omega) (by omega) (by omega) (by omega)
    exact ⟨j,y,lo,hi,hit,.step eq p⟩

theorem after (mode : Mode c) (bd : Boundary C m) (tag : Tagged c 0 C x)
    (low : C≤x+1+cap m) (neg : x<C) :
    ∃ j y, j≤C+49 ∧ C+49≤y ∧ Path c C x j y := by
  by_cases sm : m≤5
  · exact shortReturn mode bd sm tag low neg
  obtain ⟨t,v,lo,hi,top,path⟩ := afterLarge mode bd (by omega) neg low
  have time := Nat.add_sub_of_le lo
  have pos := Nat.add_sub_of_le top
  have ph := Tagged.shift (i:=t-C) (x:=v-C) (C:=C) (c:=c)
    (by rw [time,pos];exact path.tag tag)
  have g := return49 mode bd (by omega) ph (by omega)
  unfold Reaches49 at g
  rw [time,pos] at g
  obtain ⟨j,y,h,k,q⟩ := g
  exact ⟨j,y,h,k,path.trans q⟩

end Classification.Seven

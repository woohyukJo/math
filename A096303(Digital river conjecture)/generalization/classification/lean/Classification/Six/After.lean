import Classification.Six.Highest
import Classification.Six.Local
import Classification.Six.Small
import Classification.Six.Reverse
import Classification.Six.Long

namespace Classification.Six

variable {a c m C i j x y : Nat}

theorem size (hm : 2≤m) : cap m<6^m := by
  have wide : 36≤6^m := R.pow_mono hm
  by_cases small : m≤3
  · unfold cap;repeat' first | omega | split
  have : 1296≤6^m := R.pow_mono (by omega : 4≤m)
  by_cases h : m≤43
  · unfold cap;repeat' first | omega | split
  have : 300*m+600<6^m := Reverse.growth R m (by omega)
  unfold cap;repeat' first | omega | split

theorem control (hm : 2≤m) : ∃ f, Ceiling m f := by
  by_cases early : m≤43
  · exact ReverseWord.small hm early
  obtain ⟨f,g⟩ := largeRev ReverseWord.revOne ReverseWord.revWide (by omega : 44≤m)
    (-1) (by decide)
  refine ⟨f,fun j => ?_,fun j => ?_,?_⟩
  · have := (g j).2.1
    unfold cap;repeat' first | omega | split
  · have := (g j).1;omega
  intro j x le
  have u := (g j).2.2 x le (by intro e;contradiction)
  unfold ZeroCycle.Short.Radix.F at u
  omega

theorem budget (hm : 8≤m) : ∃ S, (∀ z≤cap m, R.s z≤S) ∧ cap m<6*(5*m-S-5) := by
  by_cases small : m≤43
  · have hi : cap m<432 := by unfold cap;repeat' first | omega | split
    refine ⟨16,?_,by unfold cap;repeat' first | omega | split⟩
    intro z h
    have e : R.s z=R.s (z/216)+R.s (z%216) := R.splitDigit z 3
    have : R.s (z%216)≤15 := R.lowDigits 3 _ (by change z%216<216;omega)
    rw [R.small (z/216) (by change z/216<6;omega)] at e;omega
  have eq : cap m=25*m := by unfold cap;repeat' first | omega | split
  let t := m/10
  have big : 25*m<6^t := by
    by_cases h : 5≤t
    · have : 300*t+600<6^t := Reverse.growth R t h
      unfold t at *;omega
    rw [show t=4 by unfold t at *;omega]
    unfold t at *;omega
  exact ⟨5*t,fun z h => R.lowDigits t z (by change z<6^t;omega),by unfold t;omega⟩

theorem afterLarge (mode : Mode a c) (bd : Boundary C m) (big : 8≤m)
    (neg : x<C) (low : C≤x+1+cap m) :
    ∃ j y, C≤j ∧ j≤C+6 ∧ C≤y ∧ Path c C x j y := by
  obtain ⟨S,small,b⟩ := budget big
  let gain := 5*m-S-5
  have sz : 36≤6^m := R.pow_mono bd.order
  have room := size bd.order
  have cost := bd.drop
  have pos := bd.pos
  have hc : 1≤c := by unfold Mode at mode;omega
  suffices go : ∀ n t v, t+n=6 → v<C → C≤v+1+cap m → C≤v+n*gain →
      ∃ j y, C≤j ∧ j≤C+6 ∧ C≤y ∧ Path c (C+t) v j y from
    go 6 0 x rfl neg low (by unfold gain;omega)
  intro n
  induction n with
  | zero => intro t v _ _ _ lim;rw [Nat.zero_mul] at lim;omega
  | succ n ih =>
    intro t v time below start lim
    have d := leftDigits bd.align pos (by omega : C-1-v<6^m)
    rw [show C-1-(C-1-v)=v by omega] at d
    have := small (C-1-v) (by omega)
    have clk := rightDigits bd.align (by omega : t<6^m)
    rw [R.small t (by change t<6;omega)] at clk
    let z := v+R.s v+c-R.s (C+t)
    have le : v+gain≤z := by unfold z gain;omega
    have eq : z+R.s (C+t)=v+R.s v+c := by unfold z;omega
    by_cases done : C≤z
    · exact ⟨C+t+1,z,by omega,by omega,done,.step eq (.refl _ _)⟩
    rw [Nat.succ_mul n] at lim
    obtain ⟨j,y,lo,hi,hit,p⟩ := ih (t+1) z (by omega) (by omega) (by omega) (by omega)
    exact ⟨j,y,lo,hi,hit,.step eq p⟩

theorem after (mode : Mode a c) (bd : Boundary C m) (tag : Tagged a c 0 C x)
    (low : C≤x+1+cap m) (neg : x<C) :
    ∃ j y, j≤C+36 ∧ C+36≤y ∧ Path c C x j y := by
  by_cases sm : m≤7
  · exact shortReturn mode bd sm tag low neg
  obtain ⟨t,v,lo,hi,top,path⟩ := afterLarge mode bd (by omega) neg low
  have time := Nat.add_sub_of_le lo
  have pos := Nat.add_sub_of_le top
  have ph := Tagged.shift (i:=t-C) (x:=v-C) (a:=a) (c:=c) bd.div
    (by rw [time,pos];exact path.tag tag)
  have g := return36 mode bd (by omega) ph (by omega)
  unfold Reaches36 at g
  rw [time,pos] at g
  obtain ⟨j,y,h,k,q⟩ := g
  exact ⟨j,y,h,k,path.trans q⟩

end Classification.Six

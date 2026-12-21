import Classification.Decimal.PairCycle.Short
import Classification.Decimal.PairCycle.After
import Classification.Decimal.PairCycle.Large

namespace Classification.Decimal.PairCycle
open Ascend (Path Return leftDigits)

variable {m c p i j x y v C : Nat} {f : Nat → Nat}

theorem Boundary.aligned (g : Boundary C m) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 g.1) g.2.1

theorem Deficit.ofTag (bd : Boundary C m) (time : i+j=C) (low : x<C)
    (tag : Tag c p i x) : Deficit c p j (C-1-x) := by
  have := bd.aligned
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

theorem control (mode : Mode c p) (hm : 2≤m) : Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  by_cases sm : m≤13
  · exact Short.small mode hm sm
  obtain ⟨rev,room⟩ := large (by omega : 14≤m)
  obtain ⟨f,g⟩ := rev 0 (by decide)
  refine ⟨room,f,fun i => (g i).2.1,fun i => ?_,?_⟩
  · have := (g i).1;omega
  intro i x hx _
  have h := (g i).2.2 x hx (by intro a;cases a)
  unfold ZeroCycle.Short.Radix.F at h;omega

theorem before (mode : Mode c p) (bd : Boundary C m) (small : Cap m<10^m)
    (rev : Ceiling c p m f) (time : i+j=C) (room : j≤10^m)
    (tag : Tag c p i x) (low : x<C) (bound : C-1-x≤f j) :
    Return C c (Limit m) i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,y,b,h,g⟩ := after (c:=c) bd small (by omega : C≤x+1+Cap m) low
    exact ⟨C+t,y,g.strict (by omega),by omega,h,g⟩
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have prev := rev.stay j _ bound (Deficit.ofTag bd time low tag)
    obtain ⟨_,div,pos,eq⟩ := bd
    have large := Nat.le_of_dvd pos div
    have d := leftDigits div pos (by omega : C-1-x<10^m)
    rw [show C-1-(C-1-x)=x by omega] at d
    have cost := leftDigits div pos (by omega : j<10^m)
    rw [show C-1-j=i by omega] at cost
    let z := x+D.s x+c-D.s i
    have step : z+D.s i=x+D.s x+c := by unfold z;omega
    by_cases done : C≤z
    · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,y,g,l,b,pth⟩ := ih (i:=i+1) (by omega) (by omega)
      (tag.step mode step) (by omega) (by omega)
    exact ⟨t,y,by omega,l,b,.step step pth⟩

theorem returnAt (mode : Mode c p) (bd : Boundary C m) (tag : Tag c p i x)
    (time : i+1+j=C) (room : j<10^m) (high : C≤x) (digit : D.s C≤D.s x) :
    Return C c (Limit m) i x := by
  obtain ⟨small,f,rev⟩ := control mode bd.1
  have pos := bd.2.2.1
  have div := bd.2.1
  have eq := bd.2.2.2
  have size := Nat.le_of_dvd pos div
  have := rev.bound j
  have fall := rev.fall j
  have cost := leftDigits div pos room
  rw [show C-1-j=i by omega] at cost
  let z := x+D.s x+c-D.s i
  have step : z+D.s i=x+D.s x+c := by unfold z;omega
  by_cases done : C≤z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,y,g,l,b,pth⟩ := before mode bd small rev time (Nat.le_of_lt room)
    (tag.step mode step) (by omega) (by omega)
  exact ⟨t,y,by omega,l,b,.step step pth⟩

end Classification.Decimal.PairCycle

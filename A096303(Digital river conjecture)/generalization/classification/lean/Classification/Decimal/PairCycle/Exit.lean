import Classification.Decimal.PairCycle.Before
import Classification.Decimal.PairCycle.Local

namespace Classification.Decimal.PairCycle
open Ascend (Path Reaches100 chooseBoundary)

variable {m c p i j x y C E : Nat}

def Reached (C i x : Nat) := 100 ∣ C ∧ C≤x ∧
  (i≤C ∨ ∃ m, Boundary C m ∧ i≤C+Limit m)

/-- If the position is ahead by a whole aligned block, use the highest
    differing digit to find a boundary whose next return we control. -/
theorem wait (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ C) (early : i<C)
    (top : C≤x) : ∃ B j y, B≤x ∧ i<j ∧ Path c i x j y ∧ Reached B j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  obtain ⟨j,y,prog,lim,up,path⟩ := returnAt mode bd tag eq lt high dig
  exact ⟨B,j,y,high,prog,path,bd.aligned,up,.inr ⟨m,bd,lim⟩⟩

theorem nextBlock (mode : Mode c p) (tag : Tag c p i x)
    (reached : Reached C i x) (now : C≤i) :
    ∃ j y, j≤C+100 ∧ C+100≤y ∧ Path c i x j y := by
  obtain ⟨align,high,delay⟩ := reached
  have ti := Nat.add_sub_of_le now
  have vx := Nat.add_sub_of_le high
  have localTag := Tag.shift (c:=c) (p:=p) (i:=i-C) (x:=x-C) align (by rw [ti,vx];exact tag)
  have hit : Reaches100 c C (i-C) (x-C) := by
    rcases delay with a|⟨m,bd,late⟩
    · apply start100 mode align localTag (by omega)
      have e : i-C=0 := by omega
      rw [e] at localTag ⊢
      unfold Tag at localTag
      rw [if_pos (by decide)] at localTag
      unfold Mode at mode
      unfold Ready;omega
    exact return100 mode bd localTag (by omega)
  unfold Reaches100 at hit
  rwa [ti,vx] at hit

theorem reach {i x C : Nat} (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤E) (r : Reached C i x) : ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have bound {B : Nat} (b : 100 ∣ B) (low : B≤x) : B+100≤E := by omega
  have prog : ∃ B j y, i<j ∧ j≤E ∧ Path c i x j y ∧ Reached B j y := by
    by_cases early : i<C
    · obtain ⟨B,j,y,lo,lt,q,g⟩ := wait mode tag r.1 early r.2.1
      have := bound g.1 lo
      refine ⟨B,j,y,lt,?_,q,g⟩
      rcases g.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    have le := bound r.1 r.2.1
    by_cases front : C+100≤x
    · have g : i<C+100 := by
        rcases r.2.2 with t|⟨m,_,t⟩
        · omega
        unfold Limit at t;split at t <;> omega
      obtain ⟨B,j,y,lo,lt,q,h⟩ := wait mode tag
        (Nat.dvd_add r.1 (Nat.dvd_refl _)) g front
      have := bound h.1 lo
      refine ⟨B,j,y,lt,?_,q,h⟩
      rcases h.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    obtain ⟨j,y,t,top,q⟩ := nextBlock mode tag r (by omega)
    exact ⟨C+100,j,y,q.strict (by omega),by omega,q,Nat.dvd_add r.1 (Nat.dvd_refl _),top,.inl t⟩
  obtain ⟨B,j,y,lt,hi,path,next⟩ := prog
  obtain ⟨k,z,lim,up,last⟩ := reach (i:=j) (x:=y) (C:=B) mode (tag.path mode path) align hi next
  exact ⟨k,z,lim,up,path.trans last⟩
termination_by E-i
decreasing_by omega

theorem existsBoundary (align : 100 ∣ C) (pos : 0<C) : ∃ m, Boundary C m := by
  obtain ⟨m,hm,B,t,div,drop,eq,_,high,_⟩ :=
    chooseBoundary (x:=C) align (by omega : C-1<C) (Nat.le_refl _)
  rw [show B=C by omega] at div drop
  exact ⟨m,hm,div,pos,drop⟩

/-- This includes every starting clock in the two exit criteria.
    The target may be any positive multiple of one hundred. -/
theorem exit (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤E) (good : Ready c p i x) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  have ge : i≤x := by have := good.1;unfold Mode at mode;omega
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have t : C≤i ∧ i<C+100 := by unfold C;omega
  have top : C+100≤E := by omega
  have ti := Nat.add_sub_of_le t.1
  have vx := Nat.add_sub_of_le (Nat.le_trans t.1 ge)
  have ph := Tag.shift (c:=c) (p:=p) (i:=i-C) (x:=x-C) div (by rw [ti,vx];exact tag)
  have block : Reaches100 c C (i-C) (x-C) := by
    by_cases late : 0<C ∧ i-C≤10
    · obtain ⟨m,bd⟩ := existsBoundary div late.1
      exact return100 mode bd ph (by unfold Limit;split <;> omega)
    apply start100 mode div ph (by omega)
    unfold Ready at *;omega
  unfold Reaches100 at block
  rw [ti,vx] at block
  obtain ⟨j,y,lim,high,q⟩ := block
  have next : Reached (C+100) j y := ⟨Nat.dvd_add div (Nat.dvd_refl _),high,.inl lim⟩
  obtain ⟨k,z,stop,up,r⟩ := reach mode (tag.path mode q) align (by omega) next
  exact ⟨k,z,stop,up,q.trans r⟩

end Classification.Decimal.PairCycle

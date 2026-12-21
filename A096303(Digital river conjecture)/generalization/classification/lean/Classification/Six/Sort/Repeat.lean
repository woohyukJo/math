import Classification.Six.Sort.Early
import Classification.Six.Sort.Move
import Classification.Six.Sort.Step
import Classification.Six.Sort.Size

namespace Classification.Six.Sort
open Clock

variable {h c p i j k x y : Nat} {w z v : Int} {f : Nat → Nat}

theorem advancing (s : Scale h f) : Advance h f := by
  intro c p i w g lt small
  exact ⟨advance s g lt small,walkMove s g lt (.advance (g.valid s) small)⟩

def Reset (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) (j : Nat) :=
  j<6^h ∧ ∃ x : Nat, x≤5*h+2 ∧ State h f c (3-p) j (x:Nat) ∧ Walk h c i w j (x:Nat)

theorem reset (s : Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (hit : (6^h:Nat)≤trial R h c i w) : Reset h f c p i w i := by
  have co := g.coeff
  have := ample s
  have fit : 5*h+c≤6^h := by omega
  have small := repeatSmall R fit (g.valid s) hit
  let v := trial R h c i w-(6^h:Nat)
  have low : 0≤v := small.2.1
  have hi : v<((5*h+c:Nat):Int) := small.2.2.1
  refine ⟨lt,v.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg low]
  exact ⟨repeatRow s g lt hit,walkMove s g lt (.repeatRow (g.valid s) hit)⟩

theorem Reset.prepend (path : Walk h c i w j z) (a : Reset h f c p j z k) :
    Reset h f c p i w k := by
  obtain ⟨lt,x,sm,b,r⟩ := a
  exact ⟨lt,x,sm,b,path.trans r⟩

def Delayed (h i : Nat) (w : Int) := 6^h≤w.toNat+(5*h+2)+(i+1)*(5*h+2)

theorem slow (s : Scale h f) (room : w.toNat+6^(h-1)≤6^h) (g : Delayed h i w) :
    cut h≤i := by
  by_cases early : i<cut h
  · have := Nat.mul_le_mul_left (5*h+2) early
    rw [Nat.mul_comm (5*h+2) (i+1)] at this
    have := ample s
    unfold Delayed at g
    omega
  omega

theorem force (s : Scale h f) (g : State h f c p i (x:Nat))
    (mode : Mode p c) (ready : i+1≤x+c)
    (small : x≤w.toNat+(5*h+2)+i*(5*h+2)) :
    ∃ t, Reset h f c p i (x:Nat) t ∧ Delayed h t w := by
  have tag := g.tag.tag (by omega)
  rw [Int.toNat_ofNat] at tag
  have div : 36 ∣ 6^h := Nat.pow_dvd_pow 6 (by have := s.big;omega : 2≤h)
  obtain ⟨j,y,time,high,path⟩ := Six.exit mode tag div g.time ready
  clear tag ready
  induction path with
  | refl => have := g.top;omega
  | @step t a b k z eq tail ih =>
    have := tail.order
    have lt : t<6^h := by omega
    have rule : trial R h c t a=(b:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    have step := gain g
    rw [rule,Int.toNat_ofNat,Int.toNat_ofNat] at step
    have bound : b≤w.toNat+(5*h+2)+(t+1)*(5*h+2) := by rw [Nat.succ_mul t];omega
    by_cases hit : 6^h≤b
    · exact ⟨t,reset s g lt (by rw [rule];omega),by unfold Delayed;omega⟩
    obtain ⟨next,q⟩ := advancing s g lt (by rw [rule];omega)
    rw [rule] at next q
    obtain ⟨i,r,d⟩ := ih next bound time high
    exact ⟨i,r.prepend q,d⟩

theorem firstReset (s : Scale h f) (g : State h f c p 0 w) (mode : Mode p c) :
    ∃ j, Reset h f c p 0 w j ∧ Delayed h j w := by
  obtain ⟨i,x,_,cap,a,path,ready⟩ := early s (advancing s) g mode
  obtain ⟨j,r,d⟩ := force (w:=w) s a mode ready (by omega)
  exact ⟨j,r.prepend path,d⟩

theorem finishOrReset {i : Nat} {z : Int} (s : Scale h f) (g : State h f c p i z)
    (low : z.toNat≤w.toNat+(5*h+2)+i*(5*h+2)) :
    (∃ y, State h f c p (6^h) y ∧ Walk h c i z (6^h) y) ∨
    (∃ j, Reset h f c p i z j ∧ Delayed h j w) := by
  by_cases e : i=6^h
  · subst i;exact .inl ⟨z,g,Walk.refl _ _ _ _⟩
  have lt : i<6^h := by have := g.time;omega
  have := gain g
  have cap : (trial R h c i z).toNat≤w.toNat+(5*h+2)+(i+1)*(5*h+2) := by
    rw [Nat.succ_mul i];omega
  by_cases hit : (6^h:Nat)≤trial R h c i z
  · exact .inr ⟨i,reset s g lt hit,by unfold Delayed;omega⟩
  obtain ⟨b,q⟩ := advancing s g lt (by omega)
  rcases finishOrReset s b cap with ⟨y,next,r⟩|⟨j,r,d⟩
  · exact .inl ⟨y,next,q.trans r⟩
  exact .inr ⟨j,r.prepend q,d⟩
termination_by 6^h-i
decreasing_by omega

end Classification.Six.Sort

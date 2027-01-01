import Classification.General.PreFloorProject

/-!
Iteration down the last child preserves the lead, the overshoot
and the group. It rotates the normalized phase by precisely the
number of removed clocks.
-/
namespace Classification.General.PreFloor
open Matched

variable {r : Obstruction.Row} {width : Nat → Nat} {i q h n lo hi : Nat}
  {A p : Int} {x : Nat → Nat}

/-- A parent first hit with the allowance needed for the next use. -/
structure Hit (r : Obstruction.Row) (width : Nat → Nat) (i h : Nat) (A p : Int) (lo hi : Nat)
    (x : Nat → Nat) : Prop where
  order : lo ≤ hi
  stop : hi ≤ r.b^h
  path : ExactPortion r.b A lo hi x
  ok : Group r i p
  tag : PortionPhase r.b A lo hi x p
  init : x lo+9*r.b ≤ r.b^(h-1)
  small : x lo ≤ width h
  under : ∀ t, lo ≤ t → t < hi → x t < r.b^(h+1)
  hit : r.b^(h+1) ≤ x hi

theorem Stage.child (S : Stage r width i q (h+1) A) (event : Hit r width i (h+1) A p lo hi x) :
    ∃ l u y, Hit r width i h A ((2:Int)^((r.b-1)*r.b^h)*p) l u y ∧
      u+(r.b^(h+1)-hi)=r.b^h ∧ y u=r.b^(h+1)+(x hi-r.b^(h+1+1)) := by
  have base := S.hb
  have run : BeforeTop r.b A (r.b^(h+1+1)) lo hi x := ⟨event.path,event.under⟩
  obtain ⟨s,e⟩ := S.project (by omega : 1 ≤ r.b-1) (by omega)
    event.order event.stop run event.ok event.tag event.init event.small event.hit
  let T := (r.b-1)*r.b^h
  let Y := (r.b-1)*r.b^(h+1)
  let y := drop T Y x
  have left : T ≤ s := e.pivot
  have right := e.live
  have time : hi-T+(r.b^(h+1)-hi)=r.b^h := by
    have := e.clock
    rwa [Nat.add_sub_cancel,Nat.sub_sub_self (by omega : 1 ≤ r.b),Nat.one_mul] at this
  have finish : y (hi-T)=r.b^(h+1)+(x hi-r.b^(h+1+1)) := by
    have := e.state
    rw [Nat.sub_sub_self (by omega : 1 ≤ r.b),Nat.one_mul] at this
    exact this
  refine ⟨s-T,hi-T,y,⟨by omega,by omega,e.path,S.phase event.ok _,e.tag,?_,?_,?_,by omega⟩,time,finish⟩
  · have power := (room S.base (by have := S.depth; omega : 16 ≤ h) S.price).2
    have fit : (r.b-1)*(h+1)+A.toNat+9*r.b ≤ r.b^(h-1) := Nat.le_trans
      (Nat.le_of_lt power) (Nat.pow_le_pow_right (by omega) (by omega))
    have start : x s-Y ≤ (r.b-1)*(h+1)+A.toNat := e.entry
    unfold y
    rw [drop_eval x _ left]
    omega
  · have limit := S.carry h (by have := S.depth;omega)
    have start : x s-Y ≤ (r.b-1)*(h+1)+A.toNat := e.entry
    unfold y;rw [drop_eval x _ left];omega
  intro j l u
  have := e.below j l u
  rw [Nat.sub_sub_self (by omega : 1 ≤ r.b),Nat.one_mul] at this
  exact this

private theorem add_clock (m n : Nat) :
    (2:Int)^m*2^n=2^(m+n) := by
  rw [← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_pow,
    Nat.pow_add,Int.ofNat_mul]

theorem Stage.down (S : Stage r width i q h A) (depth : q ≤ n) (short : n ≤ h)
    (event : Hit r width i h A p lo hi x) :
    ∃ l u y, Hit r width i n A ((2:Int)^(r.b^h-r.b^n)*p) l u y ∧
      u+(r.b^h-hi)=r.b^n ∧ y u=r.b^(n+1)+(x hi-r.b^(h+1)) := by
  induction h generalizing lo hi x p with
  | zero => have := S.depth;omega
  | succ h ih =>
    by_cases eq : n=h+1
    · subst n
      rw [Nat.sub_self,Int.pow_zero,Int.one_mul]
      exact ⟨lo,hi,x,event,Nat.add_sub_of_le event.stop,Nat.add_sub_of_le event.hit |>.symm⟩
    have base := S.hb
    have le : n ≤ h := by omega
    have small : Stage r width i q h A :=
      ⟨S.toSupply,by omega⟩
    obtain ⟨l,u,y,child,clock,state⟩ := S.child event
    obtain ⟨l',u',y',out,time,value⟩ := ih small le child
    have span := Nat.pow_le_pow_right (by omega : 0 < r.b) le
    have full : (r.b-1)*r.b^h+r.b^h=r.b^(h+1) := Projection.width base h
    have stop := event.stop
    have hit := event.hit
    rw [← Int.mul_assoc,add_clock,show r.b^h-r.b^n+(r.b-1)*r.b^h=r.b^(h+1)-r.b^n
      by omega] at out
    exact ⟨l',u',y',out,by omega,by omega⟩

theorem Stage.descend (S : Stage r width i q h A) (depth : q ≤ n) (short : n ≤ h)
    (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x) (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ r.b^(h-1)) (entryBound : x lo ≤ width h)
    (under : ∀ t, lo ≤ t → t < hi → x t < r.b^(h+1)) (hit : r.b^(h+1) ≤ x hi) :
    ∃ l u y, Hit r width i n A ((2:Int)^(r.b^h-r.b^n)*p) l u y ∧
      u+(r.b^h-hi)=r.b^n ∧ y u=r.b^(n+1)+(x hi-r.b^(h+1)) :=
  S.down depth short ⟨order,stop,path,ok,tag,init,entryBound,under,hit⟩

end Classification.General.PreFloor

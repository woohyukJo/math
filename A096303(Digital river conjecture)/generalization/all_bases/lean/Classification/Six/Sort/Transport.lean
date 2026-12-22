import Classification.Six.Sort.First
import Classification.Six.Sort.Jump
import Classification.Six.Sort.End
import Classification.Six.Sort.Place

namespace Classification.Six.Sort
open Clock

variable {e h d V N n x u v i : Nat} {w : Int} {f : Nat → Nat}

def trajectory (h d : Nat) (w : Int) : Nat → Int
  | 0 => w
  | i+1 => jump h d i (trajectory h d w i)

theorem traverse (s : Scale h f) (g : Carry h f d 0 w) :
    ∃ v≤6*h, inA (v+1+d) ∧ Gate.Cross R (h+h) (localDrift h d) (pos R h 0 w) v := by
  let y := trajectory h d w
  have full (i : Nat) (hi : i<6^h) :
      Carry h f d i (y i) ∧ R.Reaches (localDrift h d) (pos R h 0 w) (pos R h i (y i)) := by
    induction i with
    | zero => exact ⟨g,R.reachRefl _ _⟩
    | succ i ih =>
      obtain ⟨b,q⟩ := ih (by omega)
      obtain ⟨c,r⟩ := carryStep s b hi
      exact ⟨c,R.reachTrans q ⟨1,r⟩⟩
  have neg := negative (w:=y) s (fun i hi => (full i hi).1) (fun _ _ => rfl)
  have size := ample s
  let j := 6^h-2
  have endAt : j+1=6^h-1 := by unfold j;omega
  have small : j+1<6^h := by omega
  obtain ⟨b,q⟩ := full j (by omega)
  obtain ⟨t,r⟩ := carryStep s b small
  change Carry h f d (j+1) (y (j+1)) at t
  change _=pos R h (j+1) (y (j+1)) at r
  rw [← endAt] at neg
  let v := (-1-y (j+1)).toNat
  have bound := t.bound s
  have low : v≤6*h := by unfold v;omega
  refine ⟨v,low,?_,_,q,?_,?_⟩
  · have a := t.tag
    have := power h
    have even : 2 ∣ 6^h := Nat.dvd_trans (by decide : 2 ∣ 6^1)
      (Nat.pow_dvd_pow 6 (by have := s.big;omega))
    unfold sign side at a
    unfold inA v
    split at a <;> omega
  · have p : (pos R h j (y j):Int)=((j+1)*6^h:Nat)-1-y j := posEq R _ (b.valid s).2
    have a := (b.bound s).2
    have mul : (j+1)*6^h+6^h=6^(h+h) := by
      rw [← Nat.succ_mul,show (j+1).succ=6^h by omega,Nat.pow_add]
    change pos R h j (y j)<6^(h+h);omega
  · rw [r]
    have p : (pos R h (j+1) (y (j+1)):Int)=((j+1+1)*6^h:Nat)-1-y (j+1) :=
      posEq R _ (t.valid s).2
    rw [show j+1+1=6^h by omega,← Nat.pow_add] at p
    change _=6^(h+h)+v;unfold v;omega

theorem transport (s : Scale h f) (hd : d≤6) (small : u≤6*h)
    (a : inA (u+localDrift h d)) :
    ∃ v≤6*h, inA (v+1+d) ∧ Gate.Cross R (h+h) (localDrift h d) u v := by
  obtain ⟨w,g,start⟩ := introCarry s hd small a
  obtain ⟨v,b,tag,t,q,lim,last⟩ := traverse s g
  exact ⟨v,b,tag,t,R.reachTrans ⟨1,start⟩ q,lim,last⟩

theorem moveBlock (l : Layout e h V N n) (s : Scale h f) (lo : 3≤i) (hi : i<18)
    (low : u≤6*h) (tag : inA (u+R.s i-1))
    (hit : R.Reaches e x ((6*V+i)*6^(h+h)+u)) :
    ∃ v≤6*h, inA (v+R.s i) ∧ R.Reaches e x ((6*V+(i+1))*6^(h+h)+v) := by
  have size := ample s
  have digits : 1≤R.s i ∧ R.s i≤7 := by
    rw [digEq _ (by omega)]
    unfold dig;omega
  let d := R.s i-1
  have drift : localDrift h d=e+R.s (6*V+i) := by
    have g := l.shifts i hi
    unfold ordinary at g;unfold localDrift d;omega
  have a : inA (u+localDrift h d) := by
    have := power h;unfold inA localDrift d at *;omega
  obtain ⟨v,b,c,g⟩ := transport s (by unfold d;omega : d≤6) low a
  rw [drift] at g
  rw [show v+1+d=v+R.s i by unfold d;omega] at c
  rw [← Nat.add_assoc (6*V) i 1]
  exact ⟨v,b,c,R.reachTrans hit (Gate.crossLift R g)⟩

end Classification.Six.Sort

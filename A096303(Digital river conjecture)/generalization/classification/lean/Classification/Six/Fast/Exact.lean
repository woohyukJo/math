import Classification.Six.Fast.Approach
import Classification.Six.Fast.Speed

namespace Classification.Six.Fast

variable {h c i j x y k z T I : Nat}

theorem Below.trans (p : Below c T i x j y) (q : Below c T j y k z) :
    Below c T i x k z := by
  induction p with
  | refl => exact q
  | step low eq _ ih => exact .step low eq (ih q)

theorem below (p : Path c i x j y)
    (safe : ∀ k z, Path c i x k z → k≤j → z<T) : Below c T i x j y := by
  induction p with
  | refl => exact .refl _ _
  | @step t v w l u eq tail ih =>
    have := tail.order
    exact .step (safe _ _ (.refl _ _) (by omega)) eq (ih (fun a b q => safe a b (.step eq q)))

theorem reachLast (law : Delay) (hh : 22≤h) (eq : I+432=6^(h-1))
    (time : i≤2) (small : x≤5*h+3) (tag : Tagged 2 4 0 i x) :
    ∃ v≤60, Path 4 i x (I+2) (6*I+v) ∧ Below 4 (6^h) i x (I+2) (6*I+v) := by
  have bd := lastBoundary hh eq
  obtain ⟨t,z,lim,hit,p⟩ := six (by decide : 4≤4 ∧ 4≤7) bd.div bd.pos time tag
  have near := (nearEnd law hh eq time small tag (fromPath p) lim).2.1
  obtain ⟨y,hy,q⟩ := hold hh eq (by omega : I≤t+216) lim hit
    (fun _ _ r l => (nearEnd law hh eq time small tag (fromPath (p.trans r)) l).1)
  have whole := p.trans q
  have cap := (nearEnd law hh eq time small tag (fromPath whole) (Nat.le_refl _)).2.2 rfl
  refine ⟨y-6*I,by omega,?_⟩
  rw [Nat.add_sub_of_le hy]
  exact ⟨whole,below whole (fun _ _ r l => (nearEnd law hh eq time small tag (fromPath r) l).1)⟩

def signAt (i : Nat) := [2,4,3,1][i%4]?.getD 0

theorem signNext (i : Nat) : signAt (i+1)=2*signAt i%5 := by
  have t : ∀ u : Fin 4, signAt (u.val+1)=2*signAt u.val%5 := by decide
  have g : signAt (i%4+1)=2*signAt (i%4)%5 := t ⟨_,Nat.mod_lt _ (by decide)⟩
  unfold signAt at *
  rw [Nat.mod_add_mod,Nat.mod_mod] at g
  exact g

theorem rotate {a : Nat} (path : Track c 0 i x j y) (start : phase c 0 i x=signAt (a+i)) :
    phase c 0 j y=signAt (a+j) := by
  induction path with
  | start => exact start
  | step _ _ e ih => rw [e,ih,← signNext,Nat.add_assoc]

theorem signatures (law : Delay) (hh : 22≤h) (time : i≤2)
    (small : x≤5*h+3) (tag : Tagged 2 4 0 i x) :
    (phase 4 0 i x=signAt i ∧ Below 4 (6^h) i x (6^(h-1)-5) (6^h+6)) ∨
    (phase 4 0 i x=signAt (2+i) ∧ Below 4 (6^h) i x (6^(h-1)-13) (6^h)) := by
  have big : 1296≤6^(h-1) := R.pow_mono (by omega : 4≤h-1)
  let I := 6^(h-1)-432
  have eq : I+432=6^(h-1) := by unfold I;omega
  have m := (lastBoundary hh eq).div
  obtain ⟨v,lim,p,r⟩ := reachLast law hh eq time small tag
  have a : phase 4 0 i x=signAt (0+i) ∨ phase 4 0 i x=signAt (2+i) := by
    unfold Tagged side at tag
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      simp only [show signAt (0+0)=2 by decide,show signAt (2+0)=3 by decide,
        show signAt (0+1)=4 by decide,show signAt (2+1)=1 by decide,
        show signAt (0+2)=3 by decide,show signAt (2+2)=2 by decide] <;>
      split at tag <;> omega
  have f : signAt (0+(I+2))=3 := by unfold signAt;rw [show (0+(I+2))%4=2 by omega];rfl
  have b : signAt (2+(I+2))=2 := by unfold signAt;rw [show (2+(I+2))%4=0 by omega];rfl
  rcases close hh eq lim (p.tag tag) with ⟨d,g⟩|⟨d,g⟩
  · right
    refine ⟨a.resolve_left (fun h => ?_),?_⟩
    · have t := rotate (fromPath p) h
      rw [f] at t;unfold phase at t;omega
    rw [show 6^(h-1)-13=I+419 by omega]
    exact r.trans g
  left
  have first := a.resolve_right (fun h => by
    have t := rotate (fromPath p) h
    rw [b] at t;unfold phase at t;omega)
  rw [Nat.zero_add] at first
  rw [show 6^(h-1)-5=I+427 by omega]
  exact ⟨first,r.trans g⟩

end Classification.Six.Fast

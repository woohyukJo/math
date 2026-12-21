import Classification.Six.Fast.Exact
import Classification.Six.Fast.Landing
import Classification.Six.Fast.Periodic
import Classification.Six.Fast.Initial

namespace Classification.Six.Fast
open Clock

variable {h l u i x : Nat}

theorem readReset (lt : 0<i) :
    pos R h i ((6^h+x:Nat):Int)=pos R h (i-1) x := by
  have g := reset R h (i-1) ((6^h+x:Nat):Int)
  rw [Nat.sub_add_cancel lt,show ((6^h+x:Nat):Int)-(R.b^h:Nat)=(x:Int) by
    change ((6^h+x:Nat):Int)-(6^h:Nat)=(x:Int);omega] at g
  exact g.symm

theorem launch (law : Delay) (hh : 96≤h) (shape : h=6^l+11) (hl : 3≤l)
    (small : u≤6*(h+1)) (tag : Sort.inA (u+Sort.inner h)) :
    ((u+Sort.inner h)%5=1 ∧ R.Reaches (Sort.inner h) u (pos R h (6^(h-1)) 9)) ∨
    ((u+Sort.inner h)%5=4 ∧ R.Reaches (Sort.inner h) u (pos R h (6^(h-1)) 7)) := by
  obtain ⟨i,x,time,low,ph,t,a,b⟩ := prepare hh small tag
  have size : 216≤6^(h-1) := R.pow_mono (by omega : 3≤h-1)
  obtain ⟨p7,p9⟩ := land (by omega : 22≤h) shape hl
  have first : signAt i=(if i=0 then 2 else 4) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have other : signAt (2+i)=(if i=0 then 3 else 1) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have neq : signAt i≠signAt (2+i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  unfold Sort.inA at tag
  rcases signatures law (by omega : 22≤h) (by omega : i≤2) low ph with ⟨e,p⟩|⟨e,p⟩
  · have hit := liftBelow hh p
    rw [readReset (by omega : 0<6^(h-1)-5),show 6^(h-1)-5-1=6^(h-1)-6 by omega] at hit
    exact .inl ⟨tag.resolve_right (fun z => neq (e.symm.trans ((b z).trans other.symm))),
      R.reachTrans t (R.reachTrans hit p9)⟩
  have hit := liftBelow hh p
  change R.Reaches _ _ (pos R h (6^(h-1)-13) ((6^h+0:Nat):Int)) at hit
  rw [readReset (by omega : 0<6^(h-1)-13),show 6^(h-1)-13-1=6^(h-1)-14 by omega] at hit
  exact .inr ⟨tag.resolve_left (fun z => neq (first.trans ((a z).symm.trans e))),
    R.reachTrans t (R.reachTrans hit p7)⟩

theorem speedBranch (hh : 96≤h) (shape : h=6^l+11) (hl : 3≤l) :
    R.Reaches (Sort.inner h) (pos R h (6^(h-1)) 7) (pos R h (2*6^(h-1)+1) 11) := by
  have big : 22≤h := by omega
  have p := liftBelow hh (periodic big)
  have size : 0<6^(h-1) := R.pow_pos _
  rw [readReset (by omega : 0<2*6^(h-1))] at p
  exact R.reachTrans p (reland big shape hl)

/-- The two paths can now start on different rows. -/
def Join := ∀ L, ∃ l≥L, let h := 6^l+11
  ∃ z<6^(Sort.length h),
    R.Reaches (Sort.inner h) (pos R h (6^(h-1)) 9) z ∧
    R.Reaches (Sort.inner h) (pos R h (2*6^(h-1)+1) 11) z

theorem localMeeting (delay : Delay) (join : Join) : Sort.LocalMeeting := by
  intro L
  obtain ⟨l,level,z,lim,p,q⟩ := join (L+96)
  let h := 6^l+11
  have : l<6^l := R.grows _
  have hh : 96≤h := by unfold h;omega
  refine ⟨h,by unfold h;omega,z,lim,?_⟩
  intro u small tag
  rcases launch delay hh (by rfl : h=6^l+11) (by omega) small tag with ⟨_,a⟩|⟨_,a⟩
  · exact R.reachTrans a p
  exact R.reachTrans a (R.reachTrans (speedBranch hh (by rfl : h=6^l+11) (by omega)) q)

theorem criterion (delay : Delay) (join : Join) {e x y : Nat} (hx : Permitted e x)
    (hy : Permitted e y) : Meet 6 e x y ↔ (5 ∣ x+e ↔ 5 ∣ y+e) :=
  Sort.criterion (localMeeting delay join) hx hy

end Classification.Six.Fast

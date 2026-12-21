import Classification.Decimal.Entry
import Classification.Decimal.Interval
import Classification.Decimal.Retain

namespace Classification.Decimal
open Ascend
variable {s : Scale} {h i x j y u M : Nat}

theorem along (fit : 9*h+2≤10^h) (up : Upper h i x)
    (path : Path 2 i x j y) (time : j≤10^h-10000)
    (hit : D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x)) :
    D.Reaches (Clock.drift D h 2) u (Clock.pos D h j y) := by
  induction path with
  | refl => exact hit
  | @step k v z t w eq rest ih =>
    have lt := rest.order
    have small := (up k v (.refl _ _) (by omega)).1
    have good : Clock.Valid D h v := by
      change -((10^h:Nat):Int)≤_ ∧ _<((10^h:Nat):Int);omega
    apply ih (fun a b p => up a b (.step eq p)) time
    refine D.reachTrans hit ⟨1,?_⟩
    change D.T _ _=_
    rw [Clock.step D fit good,Clock.trial,if_pos (by omega),Int.toNat_ofNat]
    congr 1;omega

theorem marksOfUpper (hh : 40≤s.h) (entry : Entry s 0 u)
    (hi : i≤2) (start : i=2 → 10≤x) (tag : allowed 2 i x=true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x))
    (up : Upper s.h i x) : Marks s u := by
  let I := 10^s.h-10000
  have big : 100000≤10^s.h := D.pow_mono (by omega : 5≤s.h)
  have align : 100 ∣ I := Nat.dvd_sub (Nat.pow_dvd_pow 10 (by omega : 2≤s.h)) (by decide)
  have pos : 0<I := by unfold I;omega
  obtain ⟨j,y,t,top,path⟩ := alignedLower (by decide : 2≤2 ∧ 2≤5) align pos hi tag
    (fun e => .inr (start e))
  obtain ⟨z,q,lo,lim⟩ := retained (by omega) (show I=10^s.h-10000 from rfl) up path t top
  have last := along s.large up q (Nat.le_refl I) hit
  let v := z+10000-I
  apply Window.fromWindow (s:=s) (u:=u) (x:=v) (by unfold v;omega) (by unfold v;omega) entry.2.1
  have e : 10^s.h-20000+v=z := by unfold v I at *;omega
  rw [Window.point,e,Nat.add_zero]
  exact last

def UpperBound (h M : Nat) := ∀ i x, Early M i x → allowed 2 i x=true → Upper h i x

theorem fromNear (hh : 40≤s.h) (wide : 2*(9*s.h)≤M) (fit : M<10^s.h)
    (bound : UpperBound s.h M) (entry : Entry s 0 u) (near : Near s.h M u) : Marks s u := by
  obtain ⟨i,x,g,hit⟩ := prepare hh wide fit entry.1 near
  have tag := preparedLabel entry (Nat.lt_of_le_of_lt g.2.2 fit) hit
  exact marksOfUpper hh entry g.1 g.2.1 tag hit (bound i x g tag)

def Earlier (s : Scale) (M : Nat) :=
  ∀ u v w z, Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Near s.h M z

def Bounds := ∃ L, ∀ s : Scale, L≤s.l →
  ∃ M, 40≤s.h ∧ 2*(9*s.h)≤M ∧ M<10^s.h ∧ Earlier s M ∧ UpperBound s.h M

theorem toMarks (bounds : Bounds) : ToMarks := by
  obtain ⟨L,h⟩ := bounds
  refine ⟨L,?_⟩
  intro s hl u v w z i a b c
  obtain ⟨M,hh,wide,fit,early,late⟩ := h s hl
  exact fromNear hh wide fit late c.2 (early u v w z i a b c)

theorem fromBounds (bounds : Bounds) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e := fromMarks (toMarks bounds) other

end Classification.Decimal

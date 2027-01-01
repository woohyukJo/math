import Classification.General.PreWrapPair

/-! The tag of the last input of the first word suffices to recover the prescribed phase. Only forward doubling is used. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

open PreTag (roll roll_add roll_congr)

def endValue (b h g d j : Nat) (f : Nat → Nat → Nat) :=
  Chart.phase (g+(d+j):Nat) ⟨b^(h+1),f j (b^(h+1))⟩

namespace Series
variable (z : Series b h d g L allow π f)
include z

theorem last_tag (q3 : q<3) :
    roll b (b^(h+1)) (endValue b h g d (q+1) f)=endValue b h g d q f%↑(b-1) := by
  obtain ⟨p,_,phase⟩ := (z.word q (by omega)).phase
  have start := phase 0 (Nat.le_refl _) (Nat.zero_le _)
  have endpt := phase _ (Nat.zero_le _) (Nat.le_refl _)
  rw [Chart.Normal] at start
  dsimp only at start
  rw [Int.pow_zero,Int.one_mul] at start
  have first : endValue b h g d (q+1) f%↑(b-1)=p%↑(b-1) := by
    rw [← start,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    have div := mul_mod (by have := z.base;omega : 2≤b) 1 (h+1)
    rw [Nat.one_mul] at div
    unfold endValue
    rw [← z.next q q3]
    simp only [Chart.phase]
    rw [show (↑(f q 0):Int)-↑(b^(h+1):Nat)+↑(g+(d+(q+1)):Nat)-1-
        (↑(f q 0)-↑(0:Nat)+↑(g+(d+q):Nat)-1)=-(↑(b^(h+1):Nat)-↑(1:Nat)) by omega]
    exact Int.dvd_neg.mpr div
  rw [roll_congr first]
  exact endpt.symm

theorem first_tag : roll b (3*b^(h+1)) (endValue b h g d 3 f)=π%↑(b-1) := by
  have step (q : Nat) (q3 : q<3) :
      roll b ((q+1)*b^(h+1)) (endValue b h g d (q+1) f) =
        roll b (q*b^(h+1)) (endValue b h g d q f) := by
    rw [Nat.succ_mul,← roll_add]
    exact roll_congr (by rw [z.last_tag q3,Int.emod_emod]) _
  rw [step 2 (by decide),step 1 (by decide),Nat.one_mul,z.last_tag (by decide : 0<3)]
  exact z.tag

theorem shifted_tag (p : Int)
    (phase : Chart.Normal b (g+1:Nat) ⟨(b-(d+2))*b^h,↑(f 3 (b^(h+1)))⟩ p)
    (hd : d+2≤b) :
    roll b (3*b^(h+1)+(b-(d+2))*b^h) p=π%↑(b-1) := by
  rw [← roll_add,← z.first_tag]
  apply roll_congr
  unfold Chart.Normal at phase
  rw [roll,Int.emod_emod]
  dsimp only at phase
  rw [← phase]
  unfold endValue
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have hb : 2≤b := by have := z.base;omega
  have c1 := mul_mod hb 1 (h+1)
  rw [Nat.one_mul] at c1
  have c2 := mul_mod hb (b-(d+2)) h
  have c3 := Int.dvd_sub (Int.dvd_sub c1 c2) (Int.dvd_refl (↑(b-1:Nat):Int))
  simp only [Chart.phase]
  have eq : (↑(f 3 (b^(h+1))):Int)-↑((b-(d+2))*b^h:Nat)+↑(g+1:Nat)-1-
      (↑(f 3 (b^(h+1)))-↑(b^(h+1):Nat)+↑(g+(d+3):Nat)-1)=
      (↑(b^(h+1):Nat)-↑(1:Nat)-(↑((b-(d+2))*b^h:Nat)-↑(b-(d+2):Nat)))-↑(b-1:Nat) := by omega
  rw [eq]
  exact c3
end Series

end Classification.General.PreFast.Sync

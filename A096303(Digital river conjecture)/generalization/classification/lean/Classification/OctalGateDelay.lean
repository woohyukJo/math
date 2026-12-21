import Classification.OctalCellMass
namespace Classification.Octal.Cell
open GateBound

variable {h a : Nat}

theorem clockBudget (hh : 16≤h) :
    total (wt h) (late h 1)=den*radixSum^(h-1)+factor 1*(den^7*radixSum^(h-8)) := by
  have eq : late h 1=1*8^(h-1)+8^(h-8) := by
    unfold late
    rw [show h-1=7+(h-8) by omega,Nat.pow_add 8 7,Nat.add_mul]
    omega
  have g := totalSplit (k:=h-1) (n:=8^(h-8)) (by decide : 1<8)
    (O.pow_mono (by omega : h-8≤h-1))
  rw [show h-1+1=h by omega] at g
  have u := shortTotal 1 (h-1)
  rw [show 1+(h-1)=h by omega,Nat.pow_one] at u
  have w := shortTotal 7 (h-8)
  rw [show 7+(h-8)=h-1 by omega] at w
  rw [eq,g,Nat.one_mul,u,w]

theorem strictBudget (hh : 16≤h) :
    goal*total (wt h) (8^(h-8))+10020*total (wt h) (late h 1) <
      goal*total (mass h) (8^(h-4)) := by
  have base : goal*den^8+10020*(den*radixSum^7+factor 1*den^7) <
      10000*(99*(den^4*radixSum^4)) := by decide +kernel
  have strict := Nat.mul_lt_mul_of_pos_right base
    (Nat.pow_pos (show 0<radixSum by decide +kernel) (n:=h-8))
  have hi := goodBound (show 4≤h-4 by omega) 4
  rw [show 4+(h-4)=h by omega] at hi
  have up := Nat.mul_le_mul_left 10000 hi
  rw [← Nat.mul_assoc 10000 100] at up
  change _≤goal*total (mass h) (8^(h-4)) at up
  have e := shortTotal 8 (h-8)
  rw [show 8+(h-8)=h by omega] at e
  apply Nat.lt_of_lt_of_le _ up
  rw [e,clockBudget hh,show h-1=7+(h-8) by omega,show h-4=4+(h-8) by omega,
    Nat.pow_add radixSum 7,Nat.pow_add radixSum 4]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at strict ⊢
  exact strict

/-- A nonnegative comparison of coefficient a+1 needs more than
    the available clock mass before the late threshold. -/
theorem delay (ha : a=1 ∨ a=2) (hh : 16≤h) : GateDelay a h := by
  intro i j x y time small tag path
  have eq : 4096*8^(h-4)=8^h := by
    change 8^4*8^(h-4)=_
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 4≤h)]
  have reach : x<4096*8^(h-8) := by
    have e : 4096*8^(h-8)=8^(h-4) := by
      change 8^4*8^(h-8)=_
      rw [← Nat.pow_add,show 4+(h-8)=h-4 by omega]
    rw [e];exact Nat.lt_of_le_of_lt small (O.powStrict (by omega : h/2<h-4))
  have lim : late h 1≤8^h := by
    have b := Nat.mul_le_mul_right (8^(h-8)) (by decide : 1*8^7+1≤8^8)
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤h)] at b
    exact b
  by_cases done : 8^h≤y
  · have g := passage (h:=h) (M:=8^(h-8)) (N:=8^(h-4)) ha (O.pow_mono (by omega : h-8≤h-4))
      (O.pow_mono (Nat.sub_le h 4)) reach (Nat.le_trans time lim) (by rw [eq];exact done) tag path
    have cap := extendTotal (wt h) time
    have cost := strictBudget hh
    omega
  omega

end Classification.Octal.Cell

namespace Classification.Octal.GateBound

def InitialTransfer (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → FirstTwo s c

theorem withDelay {p : Data} {c : Nat} (ha : p.a=1 ∨ p.a=2)
    (g : InitialTransfer p c) : PairTasks p c := by
  obtain ⟨L,t⟩ := g
  refine ⟨L+16,?_⟩
  intro s h
  have := scaleSize s
  exact ⟨t s (by omega),Cell.delay ha (by omega)⟩

theorem fromFirstTwo (one : InitialTransfer second 1) (three : InitialTransfer first 3)
    (e : Nat) : ExactCycles 8 7 e :=
  fromTwo (withDelay (.inr rfl) one) (withDelay (.inl rfl) three) e

end Classification.Octal.GateBound

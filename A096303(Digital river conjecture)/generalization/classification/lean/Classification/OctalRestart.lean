import Classification.OctalRestartRun
namespace Classification.Octal.Restart
open Ascend Envelope Speed

variable {m a h : Nat}

/-- The hypothesis with e=0 is enough for the smaller copy.
    The new phase is read directly in the shifted coordinate X. -/
def Every (m a : Nat) := ∀ e i X, i≤8^m → 8^(m+2)≤X →
  Tagged a a 0 i X → Win (8^(m+2)) a e i X

theorem recurse (ha : a=1 ∨ a=2) (hm : 3≤m) (old : Every (m-1) a) :
    Middle m a := by
  intro i x time high ph
  have b : Case a (a+1) := ⟨ha,.inr rfl⟩
  obtain ⟨t,z,lim,up,r⟩ := runUp hm (by omega : 1≤a) time high
  have g := r.phase b ((Ascend.label b).mpr ph)
  have tag := (shiftedTag (m+1) a t z).mp ((Ascend.label b).mp g)
  have smaller := old 0 t z lim (by rw [show m-1+2=m+1 by omega];exact up) tag
  rw [show m-1+2=m+1 by omega] at smaller
  obtain ⟨j,y,stop,hit,p⟩ := smaller.plain
  let U := 8^(m+1)
  have price : a+O.s U=a+1+O.s 0 := by rw [show O.s U=1 from O.powSum _,O.s_zero]
  obtain ⟨k,w,endTime,top,q⟩ := translate price (fun _ => prefixDigits (Nat.dvd_refl U))
    (by intro v _;simp only [Nat.zero_add,O.s_zero]) p stop hit
  rw [Nat.zero_add] at q top
  have div : 64 ∣ U := Nat.pow_dvd_pow 8 (by omega : 2≤m+1)
  have big : 8^(m+2)=8*U := Nat.pow_succ'
  change k≤U+U at endTime
  change 2*U≤w at top
  have ready : Ready (2*U) k w := ⟨Nat.dvd_mul_left_of_dvd div 2,top,.inl (by omega)⟩
  have pos : 64 ∣ 8^(m+2) := Nat.pow_dvd_pow 8 (by omega : 2≤m+2)
  obtain ⟨f,v,l,reach,last⟩ := fromReady b pos (by omega) ready (q.phase b g)
  exact ⟨f,v,l,reach,r.trans (q.trans last)⟩

theorem every (ha : a=1 ∨ a=2) (hm : 2≤m) : Every m a := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro e i X time high tag
    apply approach (by omega) hm _ time high tag
    intro t x ht short ph
    by_cases eq : m=2
    · subst m
      have := short rfl
      obtain ⟨j,y,hj,top,p⟩ := base ha (by omega : 8^2+t=64 ∨ 8^2+t=65) ph
      exact finish p hj top
    have large : 3≤m := by omega
    have mid := recurse ha large (ih (m-1) (by omega) (by omega))
    have start := (shiftedTag m a t x).mp ph
    have cap : Case a a := ⟨ha,.inl rfl⟩
    have check := entry cap ht ((Ascend.label cap).mpr start)
    apply localTrial ha large mid check _ start
    unfold weight;split <;> first | omega | (split <;> omega)

theorem relaunch (ha : a=1 ∨ a=2) (hh : 64≤h) : GateBound.Relaunch a h := by
  intro i x time small tag
  have big : 300*h+600<8^h := Reverse.growth O h (by omega)
  have eq : h-2+2=h := by omega
  have g := every ha (by omega : 2≤h-2) 1 i (8^h+x) time
    (by rw [eq];omega) ((prefixTag _ _ _ _).mpr tag)
  rw [eq] at g
  have p := toRepeat g (by omega)
  rw [show ((8^h+x:Nat):Int)-(8^h:Nat)=(x:Int) by omega] at p
  exact p

end Classification.Octal.Restart

namespace Classification.Octal.GateBound

def PairTasks (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → FirstTwo s c ∧ GateDelay p.a s.h

theorem withRestart {p : Data} {c : Nat} (ha : p.a=1 ∨ p.a=2) (h : PairTasks p c) :
    AfterBurst p c := by
  obtain ⟨L,g⟩ := h
  refine ⟨L+64,?_⟩
  intro s hl
  have := scaleSize s
  have t := g s (by omega)
  exact ⟨t.1,t.2,Restart.relaunch ha (by omega)⟩

theorem fromTwo (one : PairTasks second 1) (three : PairTasks first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromThree (withRestart (.inr rfl) one) (withRestart (.inl rfl) three) e

end Classification.Octal.GateBound

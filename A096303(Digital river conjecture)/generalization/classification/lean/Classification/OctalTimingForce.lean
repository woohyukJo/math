import Classification.OctalTimingReach
import Classification.OctalTimingLate

namespace Classification.Octal.Timing
open GateBound Ascend Clock Envelope

variable {h u r : Nat} {w : Int}

def Gap (h : Nat) (w : Int) :=
  ((Fifth.entry h : Nat):Int)<w ∧ w+((35*(h-2):Nat):Int)<((6*8^(h-3):Nat):Int)

theorem force (hh : 80≤h) (s : Scene h 2 3 u) (sp : Sparse h)
    (p : Run O h 5 u (2*8^(h-1)) r w) (gap : Gap h w) :
    ∃ k, cut h≤k ∧ k<cut h+8^(h-8) ∧ RepeatAt h 5 u k := by
  have qr : 8^(h-1)=8*8^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have rl : 8^(h-2)=8*8^(h-3) := by rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have big : 300*(h-3)+600<8^(h-3) := Reverse.growth O _ (by omega)
  have : 0<8^(h-17) := O.pow_pos _
  unfold Gap Fifth.entry at gap
  by_cases rep : ∃ k, cut h≤k ∧ k<2*8^(h-1) ∧ RepeatAt h 5 u k
  · obtain ⟨k,lo,hi,hit⟩ := rep
    by_cases early : k<cut h+8^(h-8)
    · exact ⟨k,lo,early,hit⟩
    have t := timingLate hh s p hit (by unfold cut at early;omega) hi
    omega
  obtain ⟨i,n,x,t,b,a⟩ := start s sp
  obtain ⟨y,high,path⟩ := reach hh s t b a
  have run := follow s.setup a path (by omega) (fun k lo hi hit => rep ⟨k,by omega,hi,hit⟩)
  have digits : O.s w.toNat≤7*h := O.lowDigits h _ (by change _<8^h;omega)
  have ready : trial O h 5 (2*8^(h-1)) w<((8^h:Nat):Int) := by
    rw [trial,if_pos (by omega : 0≤w)];omega
  have := observed s.setup (by omega) p (by omega) run ready
  omega

end Classification.Octal.Timing

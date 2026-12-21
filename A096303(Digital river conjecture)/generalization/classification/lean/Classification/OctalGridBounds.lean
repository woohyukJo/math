import Classification.OctalGridRoute
namespace Classification.Octal.Grid
open Envelope

variable {k a i j x y h X : Nat}

theorem origin (low : x≤space k X+slack k) : At a k i x X 0 := by
  refine ⟨low,?_⟩
  intro j y p time
  change j≤0*8^(k+3) at time
  have := p.time
  rw [p.same (by omega)];exact low

theorem onePower (ha : a=1 ∨ a=2) (hh : 72≤h) :
    Bound a (a+1) 0 (8^h) (8^(h-17)) (8^h+8^(h-17)) (8^h+8^(h-17)) := by
  intro i j x y time low tag path
  let k := h-8
  have hk : 64≤k := by unfold k;omega
  have sx : space k 4096=8^h := by
    change 8^4*8^(k+4)=8^h
    rw [← Nat.pow_add,show 4+(k+4)=h by unfold k;omega]
  have tx : Grid.time k 32768=8^h := by
    change 8^5*8^(k+3)=8^h
    rw [← Nat.pow_add,show 5+(k+3)=h by unfold k;omega]
  have eq : slack k=8^(h-17) := by rw [slack,show k-9=h-17 by unfold k;omega]
  have start : x≤space k 0+slack k := by rw [eq];omega
  have b := (follow ha hk tag (origin start) shortVerified).2 path (by rw [tx];exact time)
  rw [sx,eq] at b
  exact ⟨b,fun _ => b⟩

theorem largeEntry (ha : a=1 ∨ a=2) (hh : 72≤h) :
    Delay a (a+1) 0 (7*8^(h-2)+8^(h-17)) (8^h) (8^(h-1)+8^(h-5)) := by
  intro i j x y time low tag path
  let k := h-8
  have hk : 64≤k := by unfold k;omega
  have sx : space k 448=7*8^(h-2) := by
    change (7*8^2)*8^(k+4)=_
    rw [Nat.mul_assoc,← Nat.pow_add,show 2+(k+4)=h-2 by unfold k;omega]
  have tx : Grid.time k 4097=8^(h-1)+8^(h-5) := by
    change (8^4+1)*8^(k+3)=_
    rw [Nat.succ_mul (8^4),← Nat.pow_add,show 4+(k+3)=h-1 by unfold k;omega,
      show k+3=h-5 by unfold k;omega]
  have eq : slack k=8^(h-17) := by rw [slack,show k-9=h-17 by unfold k;omega]
  have start : x≤space k 448+slack k := by rw [sx,eq];exact low
  have b := (follow ha hk tag (origin start) highVerified).2 path (by rw [tx];exact time)
  have small : slack k<8^(k+4) := O.powStrict (by omega : k-9<k+4)
  have e : 8^h=4096*8^(k+4) := by
    change 8^h=8^4*8^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)=h by unfold k;omega]
  unfold space at b;omega

/-- Move both origins by one full word at a time. -/
theorem seven (ha : a=1 ∨ a=2) (hh : 72≤h) :
    Bound a (a+1) 0 (7*8^h) (8^(h-17)) (7*8^h+8^(h-17)) (7*8^h+8^(h-17)) := by
  have floor : 7*(h+1)+3≤8^(h-17) := by
    have g : 300*(h-17)+600<8^(h-17) := Reverse.growth O _ (by omega)
    omega
  have blocks (t : Nat) (ht : t≤6) :
      Block a (a+1) 0 (0+t*8^h) (8^h) (0+t*8^h) (8^(h-17))
        (8^h+8^(h-17)) (8^h+8^(h-17)) := by
    rw [Nat.zero_add]
    apply translate (c':=a+1) (d':=0) _ _ (onePower ha hh)
    · have eq : O.s (t*8^h+0)=O.s t+O.s 0 := O.prefixSum _ _ _ (O.pow_pos _)
      rw [Nat.add_zero,O.s_zero,Nat.add_zero] at eq
      rw [eq];omega
    intro z hz
    have g := Nat.mul_le_mul_right (8^h) ht
    have high : z<8^(h+1) := by rw [Nat.pow_succ];omega
    have : O.s z≤7*(h+1) := O.lowDigits _ _ high
    omega
  have c := concat (R:=8^h) (by omega) blocks
  intro i j x y time low tag path
  have b := c (Nat.zero_le _) (by omega) (by omega) tag path
  exact ⟨by omega,fun _ => by omega⟩

end Classification.Octal.Grid

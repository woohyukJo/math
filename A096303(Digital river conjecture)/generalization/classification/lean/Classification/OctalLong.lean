import Classification.OctalMedium

namespace Classification.Octal.Ascend

/-- The exponent p is the digit length of the carry weight 7m.
    A single coefficient raise at floor 7*(p/8) suffices. -/
theorem zeroBound (p : Nat) (hp : 10≤p) : O.Rev 0 (7*p) (8^(p-2)) false := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p≤73
    · have : 4096≤8^(p-2) := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 4≤p-2)
      exact O.revMono midBase (by omega) (by omega) (by omega)
    let t := p/8
    have ht : 9≤t := by unfold t;omega
    have upper : t<p ∧ 4*t<p-2 ∧ p<8*(t+1) := by unfold t;omega
    have start : 7*p≤8^t := by
      have g : 300*t+600<8^t := Reverse.growth O t (by omega)
      omega
    have low : O.Rev 0 (7*t) (8^t) false := by
      by_cases big : 10≤t
      · exact O.revMono (ih t upper.1 big) (by omega) (by omega) (O.pow_mono (by omega : t-2≤t))
      have : 512≤8^t := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 3≤t)
      exact O.revMono lowBase (by omega) (by omega) (by omega)
    have raised : O.Rev 1 (7*t) (8^(4*t)) false :=
      O.boostFour (u:=t) (c:=1) (by omega) (by decide) low
    have pivot : O.Rev 0 (7*p) (8^t+8^(4*t)) false :=
      O.powPivot (C:=0) (L:=7*t) t (by change 7*p≤8^t+7*t;omega)
        (by change ((7*t:Nat):Int)+0≤(7*t:Nat);omega) raised
    have d : 2*8^(4*t)<8^(p-2) := O.double upper.2.1
    have u : 8^t≤8^(4*t) := O.pow_mono (by omega : t≤4*t)
    exact O.revMono pivot (by omega) (by omega) (by omega)

/-- A common bound with room for nine steps after the carry. -/
theorem longCeiling (K : Nat) (big : 518≤K) :
    ∃ p V, O.Rev (-1) K V false ∧ V<2*8^p ∧ V+9*(7*p+8)<9*K := by
  obtain ⟨q,lo,hi⟩ := O.ilog K (by omega)
  change 8^q≤K at lo
  change K<8^(q+1) at hi
  let p := q+1
  have hp : 4≤p := by
    by_cases small : q≤2
    · have : 8^(q+1)≤512 := Nat.pow_le_pow_right (by decide : 0<8) (by omega : q+1≤3)
      omega
    unfold p;omega
  have low : 8^(p-1)≤K := lo
  have top : 8^p≤8*K := by
    unfold p
    rw [Nat.pow_succ]
    omega
  have extra : ∃ W, O.Rev 0 (7*p) W false ∧ W+9*(7*p+8)<K := by
    by_cases small : p≤9
    · refine ⟨162,O.revMono lowBase (by omega) (by omega) (by omega),?_⟩
      by_cases b : p=4
      · omega
      have : 4096≤8^(p-1) := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 4≤p-1)
      omega
    refine ⟨_,zeroBound p (by omega),?_⟩
    have g : 300*(p-2)+600<8^(p-2) := Reverse.growth O _ (by omega)
    rw [show p-1=p-2+1 by omega,Nat.pow_succ] at low
    omega
  obtain ⟨W,rev,lim⟩ := extra
  change K<8^p at hi
  refine ⟨p,8^p+W,?_,by omega,by omega⟩
  apply O.powPivot (C:=-1) (L:=7*p) p
  · change K≤8^p+7*p;omega
  · change ((7*p:Nat):Int)+(-1)≤(7*p:Nat);omega
  exact rev

end Classification.Octal.Ascend

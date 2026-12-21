import Classification.Decimal.Reverse

namespace Classification.Decimal.Ascend

/-- A bound for the carry weight at digit length p. The small lengths
    use the checked upper word. For larger p a single coefficient raise
    at the shorter length p/8 suffices for the pivot. -/
private theorem weight (p : Nat) (hp : 12≤p) :
    D.Rev (-1) (9*p) (10^(p-2)) false := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p≤111
    · have : 10000≤10^(p-2) := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 4≤p-2)
      exact D.revMono upper (by omega) (by omega) (by omega)
    let t := p/8
    have ht : 12≤t := by unfold t;omega
    have sizes : t<p ∧ 4*t<p-2 ∧ p<8*(t+1) := by unfold t;omega
    have start : 9*p≤10^t := by
      have g : 300*t+600<10^t := Reverse.growth D t (by omega)
      omega
    have base : D.Rev (-1) (9*t) (10^t) false :=
      D.revMono (ih t sizes.1 ht) (by omega) (by omega) (D.pow_mono (by omega : t-2≤t))
    have raised : D.Rev 0 (9*t) (10^(4*t)) false :=
      D.boostFour (u:=t) (c:=0) (by omega) (by decide) base
    have pivot : D.Rev (-1) (9*p) (10^t+10^(4*t)) false :=
      D.powPivot (C:=-1) (L:=9*t) t (by change 9*p≤10^t+9*t;omega)
        (by change ((9*t:Nat):Int)+(-1)≤(9*t:Nat);omega) raised
    have d : 2*10^(4*t)<10^(p-2) := D.double sizes.2.1
    have u : 10^t≤10^(4*t) := D.pow_mono (by omega : t≤4*t)
    exact D.revMono pivot (by omega) (by omega) (by omega)

/-- The pivot just above K leaves room for eleven further steps. -/
theorem longCeiling (K : Nat) (big : 1000≤K) :
    ∃ p V, D.Rev (-2) K V false ∧ V<2*10^p ∧ V+11*(9*p+10)<11*K := by
  obtain ⟨q,lo,hi⟩ := D.ilog K (by omega)
  change 10^q≤K at lo
  change K<10^(q+1) at hi
  let p := q+1
  have hp : 4≤p := by
    by_cases small : q≤2
    · have : 10^(q+1)≤1000 := Nat.pow_le_pow_right (by decide : 0<10) (by omega : q+1≤3)
      omega
    unfold p;omega
  have lower : 10^(p-1)≤K := lo
  have top : 10^p≤10*K := by
    unfold p
    rw [Nat.pow_succ]
    omega
  have extra : ∃ W, D.Rev (-1) (9*p) W false ∧ W+11*(9*p+10)<K := by
    by_cases small : p≤11
    · refine ⟨224,D.revMono medium (by omega) (by omega) (by omega),?_⟩
      by_cases b : p=4
      · omega
      have : 10000≤10^(p-1) := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 4≤p-1)
      omega
    refine ⟨_,weight p (by omega),?_⟩
    have g : 300*(p-2)+600<10^(p-2) := Reverse.growth D _ (by omega)
    rw [show p-1=p-2+1 by omega,Nat.pow_succ] at lower
    omega
  obtain ⟨W,rev,lim⟩ := extra
  change K<10^p at hi
  refine ⟨p,10^p+W,?_,by omega,by omega⟩
  apply D.powPivot (C:=-2) (L:=9*p) p
  · change K≤10^p+9*p;omega
  · change ((9*p:Nat):Int)+(-2)≤(9*p:Nat);omega
  exact rev

end Classification.Decimal.Ascend

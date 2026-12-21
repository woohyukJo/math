import Classification.Six.Half.Lift
import Classification.Six.After

namespace Classification.Six.Half

/-- Only the zero displacement at clock five can cross below X. -/
private theorem alone {j v : Nat} (time : j<12) (tag : One.Mark 3 j v) :
    (j=5 ∧ v=0) ∨ R.s j≤v+R.s v+3 := by
  rw [digEq j (by omega)]
  by_cases large : 3≤v
  · right
    have : dig j≤6 := by unfold dig;omega
    omega
  rw [digEq v (by omega)]
  have test : ∀ i : Fin 12, ∀ x : Fin 3,
      phase 3 0 i.val x.val=One.code (36-i.val%36) →
      (i.val=5 ∧ x.val=0) ∨ dig i.val≤x.val+dig x.val+3 := by decide +kernel
  exact test ⟨j,time⟩ ⟨v,by omega⟩ tag

theorem twelve {c I X j v : Nat} (clock : 36 ∣ I) (space : 36 ∣ X) (pos : 0<X)
    (balance : c+R.s X=3+R.s I) (gain : R.s I+17≤R.s (X-1)+c)
    (light : R.s I≤c+4) (time : j≤6) (tag : One.Mark c (I+j) (X+v)) :
    ∃ w, Path c (I+j) (X+v) (I+12) (X+w) := by
  have big := Nat.le_of_dvd pos space
  suffices run : ∀ n t z, t+n=12 → One.Mark c (I+t) (X+z) →
      ∃ w, Path c (I+t) (X+z) (I+12) (X+w) from
    run (12-j) j v (by omega) tag
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t z eq stamp
    by_cases done : t=12
    · subst t;exact ⟨z,.refl _ _⟩
    have short : t<12 := by omega
    have clk := rightDigits (m:=2) clock (by change t<36;omega : t<6^2)
    rcases alone short (mark (by omega : 4 ∣ I) balance stamp) with ⟨rfl,rfl⟩|good
    · -- The two steps visit X−2 and then re-enter above X.
      have left := leftDigits (m:=2) space pos (by decide : 1<6^2)
      rw [show X-1-1=X-2 by omega,R.small 1 R.nontriv] at left
      have six := rightDigits (m:=2) clock (by decide : 6<6^2)
      rw [show R.s 6=1 from R.powSum 1] at six
      rw [R.small 5 (by decide)] at clk
      let u := R.s (X-2)+c-(R.s (I+6)+2)
      have path : Path c (I+5) (X+0) (I+7) (X+u) := by
        rw [Nat.add_zero X]
        refine .step (y:=X-2) (by omega) (.step (y:=X+u) ?_ (.refl _ _))
        change X+u+R.s (I+6)=_
        unfold u;omega
      obtain ⟨w,later⟩ := ih 5 (by omega) 7 u rfl (pathMark path stamp)
      exact ⟨w,path.trans later⟩
    have ge : R.s (I+t)≤z+R.s (X+z)+c := by
      by_cases small : z<36
      · rw [rightDigits (m:=2) space small];omega
      have : R.s t≤10 := R.lowDigits 2 _ (by change t<36;omega)
      omega
    let u := z+R.s (X+z)+c-R.s (I+t)
    have step : X+u+R.s (I+t)=X+z+R.s (X+z)+c := by unfold u;omega
    obtain ⟨w,later⟩ := ih (n-1) (by omega) (t+1) u (by omega) (stamp.next step)
    exact ⟨w,.step step later⟩

theorem nine : ∃ w, Path 3 0 9 12 w := by
  refine ⟨71,?_⟩
  refine .step (y:=16) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=24) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=29) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=38) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=40) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=43) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=48) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=52) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=59) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=67) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=72) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  refine .step (y:=71) (by rw [digEq _ (by decide),digEq _ (by decide)];decide) ?_
  exact .refl _ _

end Classification.Six.Half

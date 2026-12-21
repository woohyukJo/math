import Classification.OctalOne

namespace Classification.Octal.Third
open Ascend

/-- Below R=8^m the deficit R-1-x follows the reverse comparison
    with coefficient 3 because the clock has one more digit. -/
theorem retain : ∃ M, ∀ m≥M, ∀ i x y, 8^m≤x → Path 4 i x (8^(m+1)) y →
    8^m≤y+14*(m+2) := by
  obtain ⟨T,sharp⟩ := Reverse.sharp O 3 1
  refine ⟨T+5,?_⟩
  intro m hm i x y top path
  obtain ⟨E,lim,rev⟩ := sharp (7*(m+1)) (by omega)
  change 8*E≤7*(m+1) at lim
  have large : 300*m+600<8^m := Reverse.growth O m (by omega)
  obtain ⟨f,b⟩ := rev 3 (by decide)
  suffices run : ∀ j z k w, k=8^(m+1) → 8^m≤z+1+f (8^(m+1)-j) →
      Path 4 j z k w → 8^m≤w+14*(m+2) from
    run i x _ y rfl (by omega) path
  intro j z k w time low p
  induction p with
  | refl =>
    rw [time] at low
    have := (b (8^(m+1)-8^(m+1))).2.1
    omega
  | @step t z v j w eq rest ih =>
    have next := rest.order
    apply ih time
    let n := 8^(m+1)-(t+1)
    have clock : t+1+n=8^(m+1) := by unfold n;omega
    rw [show 8^(m+1)-t=n+1 by omega] at low
    change 8^m≤v+1+f n
    have cost : O.s (8^(m+1)-1-n)+O.s n=7*(m+1) :=
      O.complement _ _ (by change n<8^(m+1);omega)
    rw [show 8^(m+1)-1-n=t by omega] at cost
    by_cases reached : 8^m≤z
    · have := (b n).1;omega
    let r := 8^m-1-z
    have bound : r≤f (n+1) := by unfold r;omega
    have := (b (n+1)).2.1
    have d : O.s (8^m-1-r)+O.s r=7*m := O.complement _ _ (by change r<8^m;omega)
    rw [show 8^m-1-r=z by unfold r;omega] at d
    have g := (b n).2.2 r bound (by intro bad;cases bad)
    unfold ZeroCycle.Short.Radix.F at g
    unfold r at *;omega

end Classification.Octal.Third

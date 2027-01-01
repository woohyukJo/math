import Classification.General.WordPhase

/-!
A path below the next boundary advances at least as fast as an
attached lower word. For a negative local height the deficit can
span more than one block. Digit subadditivity handles this without
any additional case split on the number of borrowed blocks.
-/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {b U i t v w z η : Nat} {x y X Y p : Int}

theorem within (hb : 2 ≤ b) (div : b^4 ∣ U) (small : i < b^4) :
    digits b (U+b^4-1) = digits b (U+i)+digits b (b^4-1-i) := by
  obtain ⟨q,e⟩ := div
  rw [Nat.mul_comm] at e
  have formula := digits_before_boundary hb (by omega : 0 < q+1) 4 0
    (Nat.pow_pos (by omega))
  rw [Nat.sub_zero,Nat.succ_mul,← e,digits_zero,Nat.add_zero,Nat.add_sub_cancel] at formula
  have atTime := digits_prefix hb q 4 i small
  rw [← e] at atTime
  have := digits_complement hb 4 i small
  omega

theorem digit_cost (hb : 2 ≤ b) (div : b^4 ∣ U) (small : i < b^4)
    (pos : 0 ≤ x) (eq : x+η = height b U w) :
    digits b (U+i) + digits b (b^4-1-i) ≤ digits b x.toNat + η + digits b w := by
  have live : x.toNat+η+w = U+b^4-1 := by
    have positive : 0 < b^4 := Nat.pow_pos (by omega)
    unfold height at eq
    omega
  have add := digits_add_le b (x.toNat+η) w
  rw [live,within hb div small] at add
  have := PeakWord.digit_translate hb x.toNat η
  omega

theorem extract {X : Int}
    (bound : height b U v ≤ X)
    (diff : (↑(b-1 : Nat) : Int) ∣ X-height b U v)
    (localInput : X < ↑(U+b^4 : Nat)) :
    ∃ w ≤ v, w%(b-1)=v%(b-1) ∧ X=height b U w := by
  let z : Nat := ((↑(U+b^4 : Nat):Int)-1-X).toNat
  have eq : (z:Int) = (↑(U+b^4 : Nat):Int)-1-X :=
    Int.toNat_of_nonneg (by omega)
  have h : X = height b U z := by rw [height,eq]; omega
  have le : z ≤ v := by unfold height at bound h; omega
  refine ⟨z,le,?_,h⟩
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show (z:Int)-v = -(X-height b U v) by unfold height at h ⊢; omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr diff)

theorem ordinary (hb : 11 ≤ J.b) (div : J.b^4 ∣ U) (step : Step J i v z)
    (pos : 0 ≤ x) (move : y = Chart.positive J.b (J.a+η) (U+i) x.toNat)
    (bound : height J.b U v ≤ x+η)
    (diff : (↑(J.b-1 : Nat) : Int) ∣ (x+η)-height J.b U v)
    (localInput : x+η < ↑(U+J.b^4 : Nat)) :
    height J.b U z ≤ y+η := by
  obtain ⟨w,le,same,eq⟩ := extract bound diff localInput
  have cost := digit_cost (by omega : 2 ≤ J.b) div step.live pos eq
  have paid := step.price w le same
  clear step same diff localInput bound div le
  unfold height at eq ⊢
  unfold Chart.positive at move
  omega

theorem Edge.start_bound (edge : Edge J t X Y) :
    X ≤ (t:Int)+J.allowance ∧ (t:Int) < X+↑(J.b^5 : Nat) := by
  obtain ⟨U,i,v,w,_,atT,hx,_,step,_⟩ := edge
  have := step.live
  have := step.small
  have := step.lead
  unfold height at hx
  omega

theorem Edge.reset (edge : Edge J t X Y) (div : J.b^4 ∣ U)
    (start : U ≤ t) (stop : t ≤ U+J.delay) (room : J.delay < J.b^4) : X ≤ U := by
  obtain ⟨V,i,v,w,dvd,atT,hx,_,step,_⟩ := edge
  have live := step.live
  have eq : V=U := by
    by_cases low : V < U
    · have := Nat.le_of_dvd (by omega : 0 < U-V) (Nat.dvd_sub div dvd)
      omega
    by_cases high : U < V
    · have := Nat.le_of_dvd (by omega : 0 < V-U) (Nat.dvd_sub dvd div)
      omega
    omega
  have := step.wait (by omega)
  unfold height at hx
  omega

theorem Edge.lost (mem : J ∈ roster) (edge : Edge J t X Y)
    (label : Chart.Normal J.b J.a ⟨t,X⟩ p)
    (norm : Chart.Normal J.b (J.a+η) ⟨t,x⟩ p)
    (pos : 0 ≤ x) (move : y = Chart.positive J.b (J.a+η) t x.toNat)
    (attached : X ≤ x+η) (fall : y+η < Y) :
    ∃ U, J.b^4 ∣ U ∧ U ≤ t ∧ t < U+J.b^4 ∧ ↑(U+J.b^4 : Nat) ≤ x+η ∧
      Y+↑J.clearance ≤ ↑(U+J.b^4 : Nat) ∧ Y ≤ (↑t:Int)+1+J.allowance := by
  obtain ⟨U,i,v,w,div,eq,hx,hy,step,cap,lead⟩ := edge
  have live := step.live
  have diff := phase_diff norm label
  subst X Y t
  refine ⟨U,div,by omega,by omega,?_,?_,?_⟩
  · apply Int.le_of_not_gt
    intro near
    exact Int.lt_irrefl _ (Int.lt_of_lt_of_le fall
      (ordinary (base mem) div step pos move attached diff near))
  · unfold height; omega
  unfold height; omega

end Classification.General.LowerWord

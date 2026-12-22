import Classification.OctalNoMiddle

namespace Classification.Octal.RunOrder
open Clock

variable {h c u i j r s : Nat} {w z : Int}

/-- Equal elapsed time fixes all three coordinates of a legal run. -/
theorem sync (p : Run O h c u i r w) (q : Run O h c u j s z)
    (time : i+r=j+s) : i=j ∧ r=s ∧ w=z := by
  induction p generalizing j s z with
  | init =>
    cases q with
    | init => exact ⟨rfl,rfl,rfl⟩
    | advance => omega
    | repeatRow => omega
  | advance _ _ _ ih =>
    cases q with
    | init => omega
    | advance prev _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih prev (by omega)
      exact ⟨rfl,rfl,rfl⟩
    | repeatRow prev _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih prev (by omega)
      omega
  | repeatRow _ _ _ ih =>
    cases q with
    | init => omega
    | advance prev _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih prev (by omega)
      omega
    | repeatRow prev _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih prev (by omega)
      exact ⟨rfl,rfl,rfl⟩

/-- Neither the assigned row nor the repeat counter decreases with time. -/
theorem ordered (p : Run O h c u i r w) (q : Run O h c u j s z)
    (time : i+r≤j+s) : i≤j ∧ r≤s := by
  induction q with
  | init => omega
  | @advance j s z prev ok small ih =>
    by_cases e : i+r=j+1+s
    · obtain ⟨a,b,_⟩ := sync p (.advance prev ok small) e
      omega
    have := ih (by omega)
    omega
  | @repeatRow j s z prev ok big ih =>
    by_cases e : i+r=j+(s+1)
    · obtain ⟨a,b,_⟩ := sync p (.repeatRow prev ok big) e
      omega
    have := ih (by omega)
    omega

theorem laterRow (p : Run O h c u i r w) (q : Run O h c u j s z)
    (lt : i<j) : r≤s := by
  by_cases le : i+r≤j+s
  · exact (ordered p q le).2
  have := (ordered q p (by omega)).1
  omega

theorem readyMax (setup : Setup O h c u) (hi : i<8^h)
    (path : Run O h c u i r w) (ready : trial O h c i w<((8^h:Nat):Int))
    (other : Run O h c u i s z) : s≤r := by
  have ok := (safe O setup.large (fits O setup) setup.init path hi).1
  exact laterRow other (.advance path ok ready) (Nat.lt_succ_self _)

theorem readyUnique (setup : Setup O h c u) (hi : i<8^h)
    (p : Run O h c u i r w) (a : trial O h c i w<((8^h:Nat):Int))
    (q : Run O h c u i s z) (b : trial O h c i z<((8^h:Nat):Int)) :
    r=s ∧ w=z := by
  have := readyMax setup hi p a q
  have := readyMax setup hi q b p
  exact (sync p q (by omega)).2

/-- If the row has a repeat, its unique advancing input is the
    small nonnegative value obtained by subtracting the row width. -/
theorem afterRepeat (setup : Setup O h c u) (hi : i<8^h)
    (rep : GateBound.RepeatAt h c u i) (path : Run O h c u i r w)
    (ready : trial O h c i w<((8^h:Nat):Int)) :
    0≤w ∧ w<((7*h+c:Nat):Int) := by
  obtain ⟨s,z,p,big⟩ := rep
  have ok := (safe O setup.large (fits O setup) setup.init p hi).1
  obtain ⟨_,low,small,val⟩ := repeatSmall O (fits O setup) ok big
  let y := trial O h c i z-((8^h:Nat):Int)
  have q : Run O h c u i (s+1) y := .repeatRow p ok big
  change 0≤y at low
  change y<((7*h+c:Nat):Int) at small
  have top : y<((8^h:Nat):Int) := val.2
  have digits : O.s y.toNat≤7*h := O.lowDigits h _ (by change _<8^h;omega)
  have bound : 2*(7*h+c)≤8^h := twice O setup
  have advance : trial O h c i y<((8^h:Nat):Int) := by
    rw [trial,if_pos low];omega
  rw [(readyUnique setup hi path ready q advance).2]
  exact ⟨low,small⟩

end Classification.Octal.RunOrder

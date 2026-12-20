import ZeroCycle.Short.Active
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {h k H U J : Nat}
theorem neutralBound (c : R.Scene k h H U J) (i : Nat) (hi : i < b^h) (y : Int)
    (hl : -1-((D*h:Nat):Int) ≤ y) (hu : y ≤ ((D*h:Nat):Int)+D) (ph : R.EqD (R.row h D (i+1) y) 1) :
    R.Landed h U (R.row h D (i+1) y) := by
  obtain ⟨w,l,u,r⟩ := c.control R.neutralPrefix (.inl rfl)
    i hi (by have := R.low;omega) y hl hu ph
  apply R.land r
  have hh := c.large
  have clean := R.reachPhase (by omega) r ph
  have base := R.base
  have z := c.close
  by_cases pos : 0 ≤ w
  · rw [R.shiftBlock,← base] at clean ⊢
    exact c.activeSmall 0 (by decide) w pos u clean
  have pow : b^(h-1) ≤ b^h := R.pow_mono (by omega)
  let v := -1-((R.F (-1-w).toNat:Int)+(2-(D:Int))-R.s (b^h-1))
  have e : R.Reaches (R.drift h) (R.row h D (b^h) w) (R.row h D (b^h+1) v) := by
    have t := R.negRow (by omega) R.neutralPrefix (by omega : b^h-1 < b^h)
      (by omega : -(b^h:Nat) ≤ w) (by omega)
    rw [show b^h-1+1=b^h by omega] at t
    exact ⟨1,t⟩
  have clean' := R.reachPhase (by omega) e clean
  apply R.land e
  have s1 := R.complement h 0 (by omega)
  rw [Nat.sub_zero,R.s_zero] at s1
  have s2 := R.lowDigits h (-1-w).toNat (by omega)
  have hv : -1-(U:Int) ≤ v ∧ v ≤ ((D*h:Nat):Int)+D := by unfold v F; omega
  rw [← R.shiftRow,R.shiftBlock,← base] at clean' ⊢
  by_cases p : 0 ≤ v
  · rw [R.shiftRow] at clean' ⊢
    exact c.activeSmall 1 (by decide) v p (by omega) clean'
  exact c.activeLarge _ (by omega) (by omega) (by omega) clean'

def cruise (x : Nat) : Nat → Int
  | 0 => x
  | i+1 => (R.F (cruise x i).toNat:Int)+(2-(D:Int))-R.s i

theorem neutralStart (c : R.Scene k h H U J) (x : Nat) (hx : x < b^h) (ph : R.EqD (R.row h D 0 (R.mirror h x)) 1) :
    R.Landed h U (R.row h D 0 (R.mirror h x)) := by
  have hh := c.large
  have base := R.base
  have z := c.close
  let A := b^h
  let v := R.cruise x
  have start : v 0 = x := rfl
  have step (i : Nat) : v (i+1) = (R.F (v i).toNat:Int)+(2-(D:Int))-R.s i := rfl
  have move (t : Nat) (ht : t ≤ A) (good : ∀ i < t, 0 ≤ v i ∧ v i < A) :
      R.Reaches (R.drift h) (R.row h D 0 (R.mirror h x)) (R.row h D t (R.mirror h (v t))) := by
    have move := R.travel (by omega) R.neutralPrefix (by omega) (by omega : 0 ≤ t) ht v
      (fun i _ hi => ⟨(good i hi).1,(good i hi).2,by rw [step]⟩)
    rw [start] at move
    exact move.1
  by_cases ex : ∃ i, 0 ≤ i ∧ i ≤ A ∧ ¬(0 ≤ v i ∧ v i < A)
  · obtain ⟨t,_,ht,bad,before⟩ := earliest _ _ _ ex
    have good (i : Nat) (hi : i<t) : 0 ≤ v i ∧ v i < A := by
      have := before i (by omega) hi
      omega
    have clean := R.reachPhase (by omega) (move t ht good) ph
    apply R.land (move t ht good)
    have hp : 0<t := by by_cases q : t=0; subst t; unfold A at *; omega; omega
    have pr := good (t-1) (by omega)
    have e := step (t-1)
    rw [show t-1+1=t by omega] at e
    change x < A at hx
    have d := R.lowDigits h (v (t-1)).toNat (by change _ < A; omega)
    have m := R.lowDigits h (t-1) (by change _ < A; omega)
    unfold F at e
    by_cases pos : 0 ≤ v t
    · have posBound := R.neutralBound c (t-1) (by change _ < A; omega) (R.mirror h (v t))
        (by unfold mirror A at *; omega) (by unfold mirror A at *; omega)
      rw [show t-1+1=t by omega] at posBound
      exact posBound clean
    let y := -1-v t
    have l : 0 ≤ y ∧ y ≤ ((D*h:Nat):Int)+D := by unfold y; omega
    rw [show R.mirror h (v t) = ((b^h:Nat):Int)+y by unfold mirror y; omega,R.shiftRow] at clean ⊢
    by_cases last : t = b^h
    · rw [last,← R.shiftRow,R.shiftBlock,← base,R.shiftRow] at clean ⊢
      exact c.activeSmall 1 (by decide) y l.1 (by omega) clean
    exact R.neutralBound c t (by unfold A at *; omega) y (by omega) l.2 clean
  have good (i : Nat) (hi : i ≤ A) : 0 ≤ v i ∧ v i < A := by
    by_cases localBound : 0 ≤ v i ∧ v i < A
    · exact localBound
    exact (ex ⟨i,by omega,hi,localBound⟩).elim
  have clean := R.reachPhase (by omega) (move A (by omega) (fun i hi => good i (by omega))) ph
  apply R.land (move A (by omega) (fun i hi => good i (by omega)))
  have neutral : R.Neutral (b^h) (fun i => (v i).toNat) := by
    constructor
    · intro i hi
      have := good i hi
      change (v i).toNat < A
      omega
    · intro i hi
      have := good (i+1) hi
      have := step i
      omega
    intro i hi
    have e := R.rowPhase (R.reachPhase (by omega) (move i hi (fun j hj => good j (by omega))) ph)
    obtain ⟨n,eq⟩ := e
    obtain ⟨u,t⟩ := R.powPhase h
    have := R.neutralPrefix
    have := good i hi
    unfold mirror at eq
    exact ⟨u+1-n,by rw [Int.mul_sub,Int.mul_add,Int.mul_one];omega⟩
  have endpoint := R.neutral (by omega) c.size neutral
  have eq : b^h=D*b^(h-1)+b^(h-1) := by
    have := R.prefixPower (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤h)] at this
  have u := good A (by omega)
  unfold A at *
  rw [R.shiftBlock,← base] at clean ⊢
  exact c.activeLarge _ (by unfold mirror; omega) (by unfold mirror; omega)
    (by unfold mirror; omega) clean

end ZeroCycle.Short.Radix

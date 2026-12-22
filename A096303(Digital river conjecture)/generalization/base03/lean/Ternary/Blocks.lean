import Ternary.Active
namespace Ternary
variable {h k H U J : Nat}

theorem neutralBound (c : Context h k H U J) (i : Nat) (hi : i < 3^h) (y : Int)
    (hl : -1-2*(h:Int) ≤ y) (hu : y ≤ 2*(h:Int)) :
    Landed h (row h 2 (i+1) y) := by
  obtain ⟨w,l,u,r⟩ := control c.hk c.eq neutralPrefix (by decide) c.size c.bound
    i hi (by omega) y hl hu
  apply land r
  have hh := c.large
  by_cases pos : 0 ≤ w
  · rw [shiftBlock]
    exact activeSmall c 0 (by decide) w pos u
  have z := c.size.small
  have b : 3^(h-1) ≤ 3^h := Nat.pow_le_pow_right (by decide) (by omega)
  let v := -1-((F (-1-w).toNat:Int)+0-s (3^h-1))
  have e : Reaches (drift h) (row h 2 (3^h) w) (row h 2 (3^h+1) v) := by
    have t := negRow hh.2.1 neutralPrefix (by omega : 3^h-1 < 3^h)
      (by omega : -(3^h:Nat) ≤ w) (by omega)
    rw [show 3^h-1+1=3^h by omega] at t
    exact ⟨1,t⟩
  apply land e
  have s1 := s_compl h 0 (by omega)
  rw [Nat.sub_zero,s_zero] at s1
  have s2 := s_le_of_lt_pow h (-1-w).toNat (by omega)
  have hv : -1-(U:Int) ≤ v ∧ v ≤ 2*(h:Int) := by unfold v F; omega
  rw [← shiftRow,shiftBlock]
  by_cases p : 0 ≤ v
  · rw [shiftRow]
    exact activeSmall c 1 (by decide) v p (by omega)
  exact activeLarge c _ (by omega) (by omega) (by omega)

def cruise (x : Nat) : Nat → Int
  | 0 => x
  | i+1 => (F (cruise x i).toNat:Int)-s i

theorem neutralStart (c : Context h k H U J) (x : Nat) (hx : x < 3^h) :
    Landed h (row h 2 0 (mirror h x)) := by
  have hh := c.large
  let A := 3^h
  let v := cruise x
  have start : v 0 = x := rfl
  have step (i : Nat) : v (i+1) = (F (v i).toNat:Int)-s i := rfl
  have move (t : Nat) (ht : t ≤ A) (good : ∀ i < t, 0 ≤ v i ∧ v i < A) :
      Reaches (drift h) (row h 2 0 (mirror h x)) (row h 2 t (mirror h (v t))) := by
    have b := travel hh.2.1 neutralPrefix (by decide) (by omega : 0 ≤ t) ht v
      (fun i _ hi => ⟨(good i hi).1,(good i hi).2,by rw [step]; omega⟩)
    rw [start] at b
    exact b.1
  by_cases ex : ∃ i, 0 ≤ i ∧ i ≤ A ∧ ¬(0 ≤ v i ∧ v i < A)
  · obtain ⟨t,_,ht,bad,before⟩ := earliest _ _ _ ex
    have good (i : Nat) (hi : i<t) : 0 ≤ v i ∧ v i < A := by
      have := before i (by omega) hi
      omega
    apply land (move t ht good)
    have hp : 0<t := by by_cases q : t=0; subst t; unfold A at *; omega; omega
    have pr := good (t-1) (by omega)
    have e := step (t-1)
    rw [show t-1+1=t by omega] at e
    change x < A at hx
    have d := s_le_of_lt_pow h (v (t-1)).toNat (by change _ < A; omega)
    have m := s_le_of_lt_pow h (t-1) (by change _ < A; omega)
    unfold F at e
    by_cases pos : 0 ≤ v t
    · have b := neutralBound c (t-1) (by change _ < A; omega) (mirror h (v t))
        (by unfold mirror A at *; omega) (by unfold mirror A at *; omega)
      rw [show t-1+1=t by omega] at b
      exact b
    let y := -1-v t
    have l : 0 ≤ y ∧ y ≤ 2*(h:Int) := by unfold y; omega
    rw [show mirror h (v t) = ((3^h:Nat):Int)+y by unfold mirror y; omega,shiftRow]
    by_cases last : t = 3^h
    · rw [last,← shiftRow,shiftBlock,shiftRow]
      exact activeSmall c 1 (by decide) y l.1 (by omega)
    exact neutralBound c t (by unfold A at *; omega) y (by omega) l.2
  have good (i : Nat) (hi : i ≤ A) : 0 ≤ v i ∧ v i < A := by
    by_cases b : 0 ≤ v i ∧ v i < A
    · exact b
    exact (ex ⟨i,by omega,hi,b⟩).elim
  apply land (move A (by omega) (fun i hi => good i (by omega)))
  have neutral : Neutral (fun i => (v i).toNat) (3^h) := by
    constructor
    · intro i hi
      have := good i hi
      change (v i).toNat < A
      omega
    intro i hi
    have := good (i+1) hi
    dsimp only
    have := step i
    omega
  have b := lastTwo hh.2.1 c.size neutral
  have u := good A (by omega)
  unfold A at *
  rw [shiftBlock]
  exact activeLarge c _ (by unfold mirror; omega) (by unfold mirror; omega)
    (by unfold mirror; omega)

theorem through (r : Nat) : ThroughActive (scale (r+1)) := by
  let k := scale r
  let h := scale (r+1)
  have hk := scaleLower r
  have hh := scaleLower (r+1)
  obtain ⟨H,U,J,z⟩ := sizes h (by unfold h; omega)
  have c : Context h k H U J :=
    ⟨by unfold k; omega,rfl,z,expBound r⟩
  change ThroughActive h
  intro u hu
  change Landed h (2*width h+u)
  have eq : 2*width h+u = row h 2 0 u := by
    unfold width row
    rw [Nat.add_zero,Nat.mul_assoc]
    omega
  rw [eq]
  by_cases low : u < 3^h
  · have e : (u:Int) = mirror h (3^h-1-u : Nat) := by unfold mirror; omega
    rw [e]
    exact neutralStart c _ (by omega)
  have e : (u:Int) = ((3^h:Nat):Int)+(u-3^h : Nat) := by omega
  rw [e,shiftRow]
  exact neutralBound c 0 (Nat.pow_pos (by decide)) _ (by omega) (by omega)

end Ternary

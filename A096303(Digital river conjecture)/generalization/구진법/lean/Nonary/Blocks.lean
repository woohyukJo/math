import Nonary.Active
namespace Nonary
variable {h k H U J : Nat}

theorem neutralBound (c : Context h k H U J) (i : Nat) (hi : i < 9^h) (y : Int)
    (hl : -1-8*(h:Int) ≤ y) (hu : y ≤ 8*(h:Int)+8) :
    Landed h (row h 8 (i+1) y) := by
  obtain ⟨w,l,u,r⟩ := control c.hk c.eq neutralPrefix (by decide) c.size c.bound
    i hi (by omega) y hl hu
  apply land r
  have hh := c.large
  by_cases pos : 0 ≤ w
  · rw [shiftBlock]
    exact activeSmall c 0 (by decide) w pos u
  have z := c.size.small
  have b : 9^(h-1) ≤ 9^h := Nat.pow_le_pow_right (by decide) (by omega)
  let v := -1-((F (-1-w).toNat:Int)+(-6)-s (9^h-1))
  have e : Reaches (drift h) (row h 8 (9^h) w) (row h 8 (9^h+1) v) := by
    have t := negRow hh.2.1 neutralPrefix (by omega : 9^h-1 < 9^h)
      (by omega : -(9^h:Nat) ≤ w) (by omega)
    rw [show 9^h-1+1=9^h by omega] at t
    exact ⟨1,t⟩
  apply land e
  have s1 := s_compl h 0 (by omega)
  rw [Nat.sub_zero,s_zero] at s1
  have s2 := s_le_of_lt_pow h (-1-w).toNat (by omega)
  have hv : -1-(U:Int) ≤ v ∧ v ≤ 8*(h:Int)+8 := by unfold v F; omega
  rw [← shiftRow,shiftBlock]
  by_cases p : 0 ≤ v
  · rw [shiftRow]
    exact activeSmall c 1 (by decide) v p (by omega)
  exact activeLarge c _ (by omega) (by omega) (by omega)

def cruise (x : Nat) : Nat → Int
  | 0 => x
  | i+1 => (F (cruise x i).toNat:Int)-6-s i

theorem neutralStart (c : Context h k H U J) (x : Nat) (hx : x < 9^h) :
    Landed h (row h 8 0 (mirror h x)) := by
  have hh := c.large
  let A := 9^h
  let v := cruise x
  have start : v 0 = x := rfl
  have step (i : Nat) : v (i+1) = (F (v i).toNat:Int)-6-s i := rfl
  have move (t : Nat) (ht : t ≤ A) (good : ∀ i < t, 0 ≤ v i ∧ v i < A) :
      Reaches (drift h) (row h 8 0 (mirror h x)) (row h 8 t (mirror h (v t))) := by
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
    have l : 0 ≤ y ∧ y ≤ 8*(h:Int)+8 := by unfold y; omega
    rw [show mirror h (v t) = ((9^h:Nat):Int)+y by unfold mirror y; omega,shiftRow]
    by_cases last : t = 9^h
    · rw [last,← shiftRow,shiftBlock,shiftRow]
      exact activeSmall c 1 (by decide) y l.1 (by omega)
    exact neutralBound c t (by unfold A at *; omega) y (by omega) l.2
  have good (i : Nat) (hi : i ≤ A) : 0 ≤ v i ∧ v i < A := by
    by_cases b : 0 ≤ v i ∧ v i < A
    · exact b
    exact (ex ⟨i,by omega,hi,b⟩).elim
  apply land (move A (by omega) (fun i hi => good i (by omega)))
  have neutral : Neutral (fun i => (v i).toNat) (9^h) := by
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
  have b := lastEight hh.2.1 c.size neutral
  have u := good A (by omega)
  unfold A at *
  rw [shiftBlock]
  exact activeLarge c _ (by unfold mirror; omega) (by unfold mirror; omega)
    (by unfold mirror; omega)

theorem through (r : Nat) : ThroughActive (scale (r+1+1)) := by
  let k := scale (r+1)
  let h := scale (r+1+1)
  have hk := scaleLower (r+1)
  have hh := scaleLower (r+1+1)
  obtain ⟨H,U,J,z⟩ := sizes h (by unfold h; omega)
  have c : Context h k H U J :=
    ⟨by unfold k; omega,rfl,z,largeExp k (by have := scaleLower r;exact powMono (by omega : 40 ≤ scale r))⟩
  change ThroughActive h
  intro u hu
  change Landed h (8*width h+u)
  have eq : 8*width h+u = row h 8 0 u := by
    unfold width row
    rw [Nat.add_zero,Nat.mul_assoc]
    omega
  rw [eq]
  by_cases low : u < 9^h
  · have e : (u:Int) = mirror h (9^h-1-u : Nat) := by unfold mirror; omega
    rw [e]
    exact neutralStart c _ (by omega)
  have e : (u:Int) = ((9^h:Nat):Int)+(u-9^h : Nat) := by omega
  rw [e,shiftRow]
  exact neutralBound c 0 (Nat.pow_pos (by decide)) _ (by omega) (by omega)

end Nonary

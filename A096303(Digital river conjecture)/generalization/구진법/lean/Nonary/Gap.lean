import Nonary.Lagging
namespace Nonary

def pivot : Nat := 9^10

theorem powMod (j : Nat) : 9^j%8=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

theorem gapBlock {v : Nat → Int} {B j : Nat} (p : Lagging B v) (hj : 10≤j)
    (d : Nat) (hd : 1 ≤ d) (hu : d≤8) (endpt : (d+1)*9^j ≤ B)
    (start : if d=1 then v (d*9^j) ≤ (pivot:Int)-8501 else v (d*9^j) ≤ (pivot:Int)+192) :
    (∀ i ≤ 9^j, v (d*9^j+i) ≤ (pivot:Int)+843) ∧ v ((d+1)*9^j) ≤ (pivot:Int)+192 := by
  let Q := 9^j
  let a := if d=1 then 100 else 0
  let w := fun i => (v (d*Q+i)-pivot).toNat
  have big : 9^10 ≤ Q := powMono hj
  have len : d*Q+Q ≤ B := by change (d+1)*Q ≤ B at endpt; rwa [Nat.succ_mul] at endpt
  have early (i : Nat) (l : i≤a) :
      if d=1 then v (d*Q+i) ≤ (pivot:Int)-8501+81*i else v (d*Q+i) ≤ (pivot:Int)+192 := by
    by_cases first : d=1
    · rw [if_pos first] at start ⊢
      unfold a at l
      rw [if_pos first] at l
      induction i with
      | zero => simpa using start
      | succ i ih =>
        have e := ih (by omega)
        rw [← Nat.add_assoc]
        by_cases neg : v (d*Q+i)<0
        · have := p.restart (d*Q+i) (by omega) neg
          unfold pivot
          omega
        have t := p.step (d*Q+i) (by omega) (by omega)
        have h := s_le_of_lt_pow 10 (v (d*Q+i)).toNat (by unfold pivot at e;omega)
        unfold F at t
        omega
    rw [if_neg first] at start ⊢
    unfold a at l
    rw [if_neg first] at l
    rw [show i=0 by omega,Nat.add_zero]
    exact start
  have support : ∃ f : Nat → Nat → Prop,
      f a (w a) ∧ ∀ i, a ≤ i → (∀ x ≤ 80, f i x) ∧ (∀ x, f i x → x ≤ 843) ∧
      ∀ x, f i x → (d=1 → x%8=i%8) → f (i+1) (F x+2-(s i+d)) := by
    have b := early a (by omega)
    unfold w a at *
    split at b
    next first =>
      obtain ⟨f,x0,h⟩ := late100
      rw [if_pos first]
      refine ⟨f,x0 _ (by omega),fun i hi => ⟨(h i hi).1,(h i hi).2.1,?_⟩⟩
      intro x hx al
      rw [show F x+2-(s i+d)=F x+1-s i by omega]
      exact (h i hi).2.2 _ hx (al first)
    next first =>
      obtain ⟨f,h⟩ := cycleOrbit (p := 4) cycle192 0 (d-2) 0 (fun _ _ => Nat.zero_le _)
      rw [if_neg first]
      refine ⟨f,(h 0 (by omega)).1 _ (by omega),?_⟩
      intro i hi
      have hi' := h i hi
      refine ⟨fun x hx => hi'.1 x (by omega),hi'.2.1,?_⟩
      intro x hx _
      rw [show F x+2-(s i+d)=F x+0-(s i+(d-2)) by omega]
      exact hi'.2.2 x hx
  obtain ⟨f,init,hf⟩ := support
  have run (i : Nat) (l : a≤i) (u : i≤Q) : f i (w i) ∧ w i ≤ 192+(Q-i) := by
    induction l with
    | refl =>
      have := (hf a (by omega)).2.1 _ init
      have s : a≤100 := by unfold a;split <;> omega
      exact ⟨init,by omega⟩
    | @step i l ih =>
      change a ≤ i at l
      have t := ih (by omega)
      have r := hf i l
      have n := hf (i+1) (by omega)
      have bound := r.2.1 _ t.1
      have localStep : w (i+1) ≤ 80 ∨
          (w (i+1)=F (w i)+2-(s i+d) ∧ (d=1 → w i%8=i%8)) := by
        have ci : d*Q+i < B := by omega
        by_cases neg : v (d*Q+i)<0
        · have := p.restart _ ci neg
          left
          unfold w pivot
          rw [← Nat.add_assoc]
          omega
        have b := p.step _ ci (by omega)
        by_cases low : v (d*Q+i)<pivot
        · have h := s_le_of_lt_pow 10 (v (d*Q+i)).toNat (by unfold pivot at low;omega)
          left
          unfold w pivot
          rw [← Nat.add_assoc]
          unfold pivot at low
          unfold F at b
          omega
        have h := s_prefix 1 10 (w i) (by omega)
        rw [Nat.one_mul,small 1 (by decide)] at h
        change s (pivot+w i)=_ at h
        rw [show pivot+w i=(v (d*Q+i)).toNat by unfold w;omega] at h
        have cost := s_prefix d j i u
        rw [small d (by omega)] at cost
        change s (d*Q+i)=_ at cost
        right
        constructor
        · unfold F w at *
          rw [← Nat.add_assoc]
          omega
        intro he
        have al := (p.aligned (d*Q+i) (by omega) (by omega)).mod (by omega)
        rw [he,Nat.one_mul] at al low
        unfold w
        rw [he,Nat.one_mul]
        have q : Q%8=1 := powMod j
        unfold pivot at *
        omega
      rw [Nat.succ_eq_add_one]
      rcases localStep with low|⟨b,e⟩
      · exact ⟨n.1 _ low,by omega⟩
      have y : f (i+1) (w (i+1)) := by rw [b];exact r.2.2 _ t.1 e
      refine ⟨y,?_⟩
      have z := n.2.1 _ y
      by_cases last : Q-1-i ≤ 843
      · have b1 := s_compl j i u
        change s (Q-1-i)+s i=8*j at b1
        have b2 := s_le_of_lt_pow 4 (Q-1-i) (by omega)
        have b3 := s_le_of_lt_pow 4 (w i) (by omega)
        unfold F at b
        omega
      omega
  have ea : a≤Q := by unfold a;split <;> omega
  constructor
  · intro i hi
    by_cases l : a≤i
    · have := (hf i l).2.1 _ (run i l hi).1
      unfold w Q at *
      omega
    have := early i (by omega)
    unfold a at l
    unfold Q at *
    split at this <;> split at l <;> omega
  have b := (run Q ea (by omega)).2
  unfold w Q at b
  rw [Nat.succ_mul]
  omega
end Nonary

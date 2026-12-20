import ZeroCycle.Short.TranslatedGap
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem neutralBlock {h H U J Q : Nat} (hh : 10000≤h) (s : R.Size h H U J)
    (hq : Q=b^(h-1)) (eq : b^h=D*Q+Q) {v : Nat → Nat} (tr : R.Neutral (b^h) v)
    (d : Nat) (hd : 1≤d) (hu : d≤D)
    (prior : if d=1 then 2*v (d*Q)+b^(h-3)≤2*(D*Q) else v (d*Q)≤D*Q+H) :
    v ((d+1)*Q) ≤ D*Q+H := by
  let L := D*Q
  let a := if d=1 then J else 0
  let w := fun i => v (d*Q+i)-L
  let p := 8*(h/128)+1
  have hJ : J=b^p := by
    exact s.periodEq
  have ps : p≤h-1 := s.short
  have l : J≤Q := by rw [hJ,hq];exact R.pow_mono ps
  have low := R.low
  have base := R.base
  have floor := s.floor
  have u := s.peak
  have delay := s.delay
  have q := R.pow_mono (by omega : h-3≤h-1)
  have dim := Nat.mul_le_mul_right Q hu
  have len (i : Nat) (hi : i<Q) : d*Q+i<b^h := by omega
  have al : a≤Q := by unfold a;split <;> omega
  have first : w a≤H := by
    unfold a w
    split at prior
    next first =>
      rw [if_pos first]
      have early (i : Nat) (hi : i≤J) : v (d*Q+i)≤v (d*Q)+(D*h)*i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have bnd := ih (by omega)
          have c := tr.2 _ (len i (by omega))
          have := R.lowDigits h _ (tr.1 _ (by have := len i (by omega);omega : d*Q+i≤b^h))
          rw [← Nat.add_assoc,Nat.mul_succ]
          unfold F at c
          omega
      have y := early J (by omega)
      have m' := Nat.mul_le_mul (show 2*J≤4*(J+R.startup+5) by omega)
        (show D*h≤D*h+2*D+1 by omega)
      rw [Nat.mul_assoc 2,Nat.mul_comm J] at m'
      unfold L;omega
    next other =>
      rw [if_neg other,Nat.add_zero]
      unfold L;omega
  have support : ∃ f : Nat → Nat → Prop, ∀ i, a≤i →
      (∀ x≤H,f i x) ∧ (∀ x, f i x → x≤U) ∧
      (∀ x, f i x → R.EqD x ((i:Int)+d-1) → ∀ y, y+R.s i+d=R.F x+2 → f (i+1) y) ∧
      (i%b^p=0 → ∀ x,f i x → x≤H) := by
    by_cases one : d=1
    · obtain ⟨f,g⟩ := s.period 0
      refine ⟨f,fun i hi => ?_⟩
      rw [show a=J by simp [a,one]] at hi
      have c := g i hi
      exact ⟨c.1,c.2.1,fun x hx ph y hy => c.2.2.1 x hx (by intro _; obtain ⟨m,xh⟩ := ph;exact ⟨m,by omega⟩) y
        (by omega),c.2.2.2⟩
    obtain ⟨f,g⟩ := R.periodic s.cycle 0 (d-2) 0 (fun _ _ => Nat.zero_le _)
    refine ⟨f,fun i _ => ?_⟩
    have c := g i (by omega)
    exact ⟨c.1,c.2.1,fun x hx ph y hy => c.2.2.1 x hx (by intro _; obtain ⟨m,xh⟩ := ph;exact ⟨m,by omega⟩) y
      (by omega),c.2.2.2⟩
  obtain ⟨f,hf⟩ := support
  have run (i : Nat) (hi : a≤i) (bnd : i≤Q) : f i (w i) := by
    induction hi with
    | refl => exact (hf a (by omega)).1 _ first
    | @step i hi ih =>
      change a≤i at hi
      change f (i+1) (w (i+1))
      have m := ih (by omega)
      have g := hf i hi
      have r := hf (i+1) (by omega)
      have x := g.2.1 _ m
      have cost := R.prefixSum d (h-1) i (by omega)
      rw [← hq,R.small d (by omega)] at cost
      have e := tr.2 _ (len i bnd)
      rw [cost] at e
      by_cases next : v (d*Q+i+1)<L
      · apply r.1;unfold w;rw [← Nat.add_assoc];omega
      by_cases sm : v (d*Q+i)<L
      · have := R.lowDigits h (v (d*Q+i)) (tr.1 _ (Nat.le_of_lt (len i bnd)))
        apply r.1
        unfold w
        rw [← Nat.add_assoc]
        unfold F at e;omega
      have t := R.prefixSum D (h-1) (w i) (by omega)
      rw [← hq,show D*Q+w i=v (d*Q+i) by unfold w L at *;omega,R.small D (by omega)] at t
      apply g.2.2.1 _ m
      · obtain ⟨m,q⟩ := tr.phase (d*Q+i) (Nat.le_of_lt (len i bnd))
        have t1 := R.blockPhase (j:=h-1) (by omega : d<b)
        rw [← hq] at t1
        obtain ⟨n,z⟩ := t1
        exact ⟨n+m-Q,by rw [Int.mul_sub,Int.mul_add];unfold w L at *;omega⟩
      unfold F w at *
      rw [← Nat.add_assoc]
      omega
  have atQ := (hf Q al).2.2.2 (by rw [hq];exact R.exactMod ps) _ (run Q al (by omega))
  unfold w L at atQ
  rw [Nat.succ_mul]
  omega

theorem neutral {h H U J : Nat} (hh : 10000≤h) (s : R.Size h H U J)
    {v : Nat → Nat} (tr : R.Neutral (b^h) v) : v (b^h) ≤ D*b^(h-1)+H := by
  let Q := b^(h-1)
  have eq : b^h=D*Q+Q := by
    have := R.prefixPower (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤h)] at this
  have g := R.translatedGap hh (Q:=Q) rfl eq tr
  have blocks (d : Nat) (l : 1≤d) (u : d≤D) : v ((d+1)*Q)≤D*Q+H := by
    induction l with
    | refl => exact R.neutralBlock hh s rfl eq tr _ (by omega) u (by simpa using g)
    | @step d l ih =>
      change 1≤d at l
      exact R.neutralBlock hh s rfl eq tr (d+1) (by omega) u (by rw [if_neg (by omega : d+1≠1)];exact ih (by omega))
  have t := blocks D R.dPos (by omega)
  rw [Nat.succ_mul,← eq] at t
  exact t
end ZeroCycle.Short.Radix

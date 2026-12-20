import PowerFamily.LagStart
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Diagonal (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l≤i → i<n → v (i+1)+R.s i = R.F (v i)+1
def InPhase (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l≤i → i≤n → R.EqD (v i) i

theorem lagStart {l t : Nat} {v : Nat → Nat} (flow : R.Diagonal l t v)
    (al : R.InPhase l t v) (init : v l ≤ R.H)
    (kind : (∀ i, l≤i → i≤t → v i<i) ∨ R.M+2*b ≤ l) :
    ∀ i, l≤i → i≤t → i≤R.B → v i≤R.M+b ∧ (i=2*R.M → v i<R.M+b) ∧
      (i=R.B → v i ≤ R.M) := by
  have d := R.base
  have pos := R.low
  have size := R.Hbounds
  have sm := R.Mpos
  have big := R.Blarge
  intro i hi hu hb
  induction hi with
  | refl => omega
  | @step i hi ih =>
    change l ≤ i at hi
    obtain ⟨up,edge,_⟩ := ih (by omega) (by omega)
    have a := al _ hi (by omega)
    have p := al _ (by omega : l≤i+1) hu
    have e := flow _ hi hu
    rw [Nat.succ_eq_add_one]
    by_cases low : i<R.M
    · have f := kind.resolve_right (by omega)
      have := f (i+1) (by omega) hu
      omega
    by_cases first : i=R.M
    · have f := kind.resolve_right (by omega)
      have x := f i hi (by omega)
      have w := a.symm.step (by omega)
      subst i
      have := R.squareZero (x:=v R.M) (by omega) a
      omega
    have hstep := R.squareMove (by omega : R.M<i) hb a up (by
      intro h
      have q := (R.squareCost _ (by omega) hb).2 h
      rcases kind with k|k
      · have := k i hi (by omega)
        omega
      omega)
    have digit := R.squareBound up
    refine ⟨by omega,?_,?_⟩
    · intro eq
      have h := R.oneAboveM (x:=R.M-1) (by omega)
      have c := R.complement 2 0 (R.pow_pos 2)
      change R.s (R.M-1-0)+_=D*2 at c
      rw [Nat.sub_zero,R.s_zero] at c
      rw [show R.M+(R.M-1)=i by omega] at h
      by_cases g : v i=R.M+b
      · have m := a.trans (show R.EqD i R.M from by
          obtain ⟨r,u⟩ := R.Mphase
          exact ⟨r,by omega⟩)
        -- At i=2M−1 the residue is 1, whereas M+b has residue 2.
        have z := (R.Mphase.add R.bphase).symm.trans (by
          rw [← Int.natCast_add,← g]; exact m.trans R.Mphase)
        have := z.step (by omega)
        omega
      unfold F at e
      omega
    intro eq
    have c := R.complement 3 0 (R.pow_pos 3)
    change R.s (R.B-1-0)+_=D*3 at c
    rw [Nat.sub_zero,R.s_zero,show R.B-1=i by omega] at c
    unfold F at e
    rw [eq] at p
    have w := (p.trans R.Bphase).trans R.Mphase.symm
    rw [← eq] at w
    by_cases h : R.M < v (i+1)
    · have := w.step (by omega); omega
    omega

theorem lagWord {l t : Nat} {v : Nat → Nat} (flow : R.Diagonal l t v)
    (al : R.InPhase l t v) (init : v l ≤ R.H)
    (kind : (∀ i, l≤i → i≤t → v i<i) ∨ R.M+2*b ≤ l) (lt : l≤t) (ht : t≤b^4) :
    v t≤2*R.B ∧ (t=b^4 → v t≤R.H) := by
  have size := R.Hbounds
  have sm := R.Mpos
  have big := R.Blarge
  have large := R.Llarge
  have range := R.rangeBound
  have first := R.lagStart flow al init kind
  have peak (i : Nat) (hi : l≤i) (u : i≤t) (m : R.B≤i) : v i ≤ R.cap (i-R.B) := by
    induction hi with
    | refl => have := R.capRange (l-R.B);omega
    | @step i hi ih =>
      change l ≤ i at hi
      by_cases h : i < R.B
      · have a := first _ (by omega : l≤i+1) u (by omega)
        have := R.capRange (i.succ-R.B)
        rw [Nat.succ_eq_add_one] at *
        omega
      have a := ih (by omega) (by omega)
      have d := al _ hi (by omega)
      have s1 : R.EqD (v i) (((i-R.B:Nat):Int)+1) := by
        obtain ⟨z,q⟩ := d
        obtain ⟨j,w⟩ := R.Bphase
        exact ⟨j+z,by rw [Int.mul_add];omega⟩
      have c := R.capStep (i-R.B) _ (by omega) s1 a
      have s2 : R.s i = 1+R.s (i-R.B) := by
        let q := i/R.B
        let r := i%R.B
        have hp : 0<R.B := R.pow_pos _
        have lo : 1≤q := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul];omega)
        have up : q<b := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← R.Lmul];omega)
        have hr : r<R.B := Nat.mod_lt _ hp
        have eq : i=q*R.B+r := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
        have x := R.prefixSum q 3 r hr
        have y := R.prefixSum (q-1) 3 r hr
        rw [R.small q up] at x
        rw [R.small (q-1) (by omega)] at y
        change R.s (q*R.B+r)=_ at x
        change R.s ((q-1)*R.B+r)=_ at y
        rw [← eq] at x
        have lq := Nat.mul_le_mul_right R.B lo
        rw [Nat.one_mul] at lq
        rw [Nat.sub_mul,Nat.one_mul,show q*R.B-R.B+r=i-R.B by omega] at y
        omega
      rw [show i.succ-R.B=i-R.B+1 by omega,Nat.succ_eq_add_one]
      have := flow i hi u
      omega
  have bound (i : Nat) (l' : l≤i) (u : i≤t) : v i ≤ R.ceiling := by
    by_cases h : R.B ≤ i
    · exact Nat.le_trans (peak _ l' u h) (R.capRange _).2
    have := first i l' u (by omega)
    unfold ceiling V
    omega
  refine ⟨by have := bound _ lt (by omega);omega,?_⟩
  intro e
  subst t
  by_cases late : b^4 < l+5*R.M
  · have aux (j : Nat) (hj : l≤j) (hu : j≤b^4) : v j ≤ R.H := by
      induction hj with
      | refl => exact init
      | @step j hj ih =>
        change l≤j at hj
        change v (j+1) ≤ R.H
        have d := (R.floorTail j (by omega) hu).2 (by omega)
        have := R.Hbound (ih (by omega))
        have := flow j hj hu
        omega
    exact aux _ lt (by omega)
  apply False.elim
  apply R.forceReturn (bound _ (by omega) (by omega))
  intro i hi hu
  have d := R.belowTwo (v i) (by have := bound i (by omega) (by omega);omega)
  have a := al (i+1) (by omega) hu
  have e := al i (by omega) (by omega)
  have t := flow i (by omega) hu
  unfold F at t
  rw [Int.natCast_add] at a
  exact ⟨a.trans (e.symm.offset 1), by omega⟩

end PowerFamily.Radix

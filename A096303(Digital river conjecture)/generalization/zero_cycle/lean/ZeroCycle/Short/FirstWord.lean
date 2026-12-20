import ZeroCycle.Short.Sizes
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Translate an aligned strict segment at a one-digit prefix. -/
theorem segmentCap {k q : Nat} (hk : 8≤k) (hq : 1≤q) (hu : q≤D)
    (v : Nat → Nat) (h : R.Diagonal (q*b^k) (q*b^k+b^k) v)
    (al : R.InPhase (q*b^k) (q*b^k+b^k) v)
    (lag : ∀ i, q*b^k≤i → i≤q*b^k+b^k → v i<i) :
    2*v (q*b^k+b^k)+b^(k-1) ≤ 2*(q*b^k+b^k) := by
  let A := q*b^k
  let y := fun i => (v (A+i):Int)-A
  have d := R.base
  have c (i : Nat) (hi : i<b^k) : R.s (A+i)=q+R.s i := by
    unfold A; rw [R.prefixSum _ _ _ hi,R.small q (by omega)]
  change R.Diagonal A (A+b^k) v at h
  change R.InPhase A (A+b^k) v at al
  change ∀ i, A≤i → i≤A+b^k → v i<i at lag
  have t : R.Lag k y := by
    constructor
    · intro i hi
      have := lag (A+i) (by omega) (by omega)
      unfold y;omega
    · intro i hi l
      have a := lag (A+i) (by omega) (by omega)
      have e := h (A+i) (by omega) (by omega)
      have u := c (y i).toNat (by unfold y;omega)
      rw [show A+(y i).toNat=v (A+i) by unfold y at *;omega] at u
      rw [c i hi] at e
      unfold y F at *
      rw [← Nat.add_assoc]
      omega
    · intro i hi l
      have e := h (A+i) (by omega) (by omega)
      have p := R.digitUnder (k:=k) (d:=q) (by omega) (by unfold y A at *;omega : v (A+i)<q*b^k)
      rw [c i hi] at e
      unfold y F at *
      rw [← Nat.add_assoc]
      omega
    intro i hi _
    obtain ⟨m,w⟩ := al (A+i) (by omega) (by omega)
    exact ⟨m,by unfold y;omega⟩
  have := R.lagCap (by omega) t
  unfold y A at *
  omega

variable {R} {k M U H V J : Nat} {v : Nat → Int}

theorem Size.bounds (z : R.Size k H V J) (hk : 10≤k) :
    8*(V+1)≤b^(k-1) ∧ J < b^k ∧ H≤V := by
  have p := R.pow_mono (by omega : k-3≤k-1)
  have q := R.pow_mono (by omega : k-1≤k)
  have a := z.peak
  have d := z.delay
  have e := Nat.le_mul_of_pos_right (4*(J+R.startup+5)) (by omega : 0<D*k+2*D+1)
  obtain ⟨f,g⟩ := z.forward 0
  have l := g 0 (by omega)
  exact ⟨by omega,by omega,l.2.1 _ (l.1 H (by omega))⟩

theorem Track.lateEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (i : Nat) (hi : J≤i) (hu : i≤M) (outside : v i<0 ∨ (M:Int)≤v i) :
    v M=M ∨ v M≤V := by
  obtain ⟨f,hf⟩ := z.late
  have floor := z.floor
  by_cases e : i=M
  · subst i
    have := h.last
    omega
  have aux (t : Nat) (l : i+1≤t) (u : t≤M) : f t (v t).toNat := by
    induction l with
    | refl =>
      have := (h.restart i (by omega) outside).1
      exact (hf _ (by omega)).1 _ (by omega)
    | @step j hj ih =>
      change i+1≤j at hj
      change f (j+1) (v (j+1)).toNat
      by_cases o : v j<0 ∨ (M:Int)≤v j
      · have := (h.restart j u o).1
        exact (hf _ (by omega)).1 _ (by omega)
      by_cases neg : v (j+1)<0
      · exact (hf _ (by omega)).1 _ (by omega)
      have t := h.diag j u (by omega) (by omega)
      apply (hf j (by omega)).2.2 _ (ih (by omega)) (by
        intro _
        rw [show ((v j).toNat:Int)=v j by omega]
        simpa using h.phase j (by omega))
      omega
  have := (hf M (by omega)).2.1 _ (aux _ (by omega) (by omega))
  omega

theorem Track.firstEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10≤k) (hm : M=D*b^k) :
    v M=M ∨ 2*v M+(b^(k-1):Nat)≤2*(M:Int) := by
  have l := R.low
  have d := R.base
  have m := R.pow_mono (by omega : k-1≤k)
  have w := z.bounds hk
  let A := (D-1)*b^k
  have e : A+b^k=M := by unfold A;rw [← Nat.succ_mul,show (D-1).succ=D by omega,hm]
  have p : b^k ≤ A := Nat.le_mul_of_pos_left _ (by omega : 0<D-1)
  by_cases ex : ∃ i, A≤i ∧ i≤M ∧ (v i<0 ∨ (M:Int)≤v i)
  · obtain ⟨i,a,u,o⟩ := ex
    have := h.lateEnd z i (by omega) u o
    omega
  have inside (i : Nat) (a : A≤i) (u : i≤M) : Inside v M i := by
    by_cases bnd : v i<0 ∨ (M:Int)≤v i
    · exact (ex ⟨i,a,u,bnd⟩).elim
    unfold Inside;omega
  let x := fun i => (v i).toNat
  have gx (i : Nat) (a : A≤i) (u : i≤M) : (x i:Int)=v i := by
    have := (inside _ a u).1
    unfold x;omega
  have flow : R.Diagonal A M x := by
    intro i a u
    have t := h.diag i u (inside _ a (by omega)).1 (inside _ a (by omega)).2
    have f := gx (i+1) (by omega) u
    unfold x at *
    omega
  have al : R.InPhase A M x := by intro i a u;rw [gx i a u];exact h.phase i u
  have lag (i : Nat) (a : A≤i) (u : i≤M) : x i<i := by
    by_cases q : i≤x i
    · have := gx i a u
      obtain ⟨j,t,r,g⟩ := h.forced hm (Nat.le_refl _) u (by omega)
      have := (inside j (by omega) r).2
      omega
    omega
  have cap := R.segmentCap (k:=k) (q:=D-1) (by omega) (by omega) (by omega) x
    (by rw [e];exact flow) (by rw [e];exact al) (by rw [e];exact lag)
  rw [e] at cap
  have := gx M (by omega) (by omega)
  omega
end ZeroCycle.Short.Radix

import Classification.General.BarrierCarry
import Classification.General.ReverseChart
import Classification.General.Columns

/-!
Waiting at an aligned level (PhaseBridgeDelay §3). The watched level
can move up, as can its order. The reverse clock counts down to the
current level. A fresh reverse word starts at every crossing from
above, including a crossing at which the level changes.
-/
namespace Classification.General.WaitLevel

variable {b B k K P t E : Nat} {A x y : Int} {X : Nat → Int}

/-- Exact number of trailing zero digits, for a positive level. -/
def Exact (b B k : Nat) : Prop :=
  ∃ p : Nat, 0 < p ∧ ¬ b ∣ p ∧ B = p*b^k

def Close (b B k : Nat) (x : Int) : Prop :=
  (B : Int) - 1 - ↑(5*((b-1)*k)/4 : Nat) ≤ x

theorem Exact.dvd (order : Exact b B k) : b^k ∣ B := by
  obtain ⟨p,_,_,rfl⟩ := order
  exact Nat.dvd_mul_left _ _

theorem Exact.lower (order : Exact b B k) : b^k ≤ B := by
  obtain ⟨p,hp,_,rfl⟩ := order
  exact Nat.le_mul_of_pos_left _ hp

theorem Exact.next (order : Exact b B k) (hb : 2 ≤ b) : ¬ b^(k+1) ∣ B := by
  obtain ⟨p,_,hn,rfl⟩ := order
  rw [Nat.pow_succ']
  exact fun d => hn (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by omega)) d)

theorem Exact.of_dvd (hb : 2 ≤ b) (pos : 0 < B) (aligned : b^k ∣ B) :
    ∃ j, k ≤ j ∧ Exact b B j := by
  obtain ⟨j,d,unit⟩ := trailing_exists hb pos
  have le : k ≤ j := by
    by_cases lt : j < k
    · exact False.elim (unit (Nat.dvd_trans (Nat.pow_dvd_pow b lt) aligned))
    omega
  obtain ⟨p,he⟩ := d
  have hp : 0 < p := by
    by_cases zero : p = 0
    · rw [zero,Nat.mul_zero] at he
      omega
    omega
  refine ⟨j,le,p,hp,?_,he.trans (Nat.mul_comm _ _)⟩
  rintro ⟨q,eq⟩
  exact unit ⟨q, by rw [he,eq,Nat.pow_succ,Nat.mul_assoc]⟩

theorem Exact.simple {j : Nat} (hj : 1 ≤ j) (small : j < b) :
    Exact b (j*b^k) k :=
  ⟨j,hj,fun d => Nat.not_le_of_gt small (Nat.le_of_dvd hj d),rfl⟩

/-- The complement identity, expressed in terms of the level itself. -/
theorem Exact.digits_before (order : Exact b B k) (hb : 2 ≤ b)
    (early : t < B) (near : B ≤ t+b^k) :
    digits b t + digits b (B-1-t) + 1 = digits b B + (b-1)*k := by
  obtain ⟨p,hp,unit,rfl⟩ := order
  have cost := digits_before_boundary hb hp k (p*b^k-1-t) (by omega)
  rw [show p*b^k-1-(p*b^k-1-t) = t by omega] at cost
  have dec := digits_pred hb (x := p) (r := 0) (by simp) (by simpa using unit)
  rw [digits_shift hb]
  omega

/-- A single cutoff supplies the reverse estimate at every later order. -/
structure Ready (b : Nat) (A : Int) (K : Nat) : Prop where
  base : 3 ≤ b
  pos : 0 < K
  bound : ∀ k, K ≤ k →
    Reverse.Bounded b (-A) ((b-1)*k + (A.natAbs+2)) ((b-1)*k+k/4)

theorem eventually_ready (hb : 3 ≤ b) (A : Int) : ∃ K, Ready b A K := by
  obtain ⟨N,limit⟩ := Reverse.affine_tight (by omega : 2 ≤ b) (-A)
    (by omega : 0 < b-1) (A.natAbs+2) (by decide : 0 < 4)
  exact ⟨N+1,hb,Nat.succ_pos _,fun k hk => limit k (by omega)⟩

theorem Ready.mono (ready : Ready b A K) {L : Nat} (le : K ≤ L) : Ready b A L :=
  ⟨ready.base,Nat.lt_of_lt_of_le ready.pos le,fun k hk => ready.bound k (Nat.le_trans le hk)⟩

/-- A witnessed reverse comparison for the deficit below B. At or
above B the deficit reads zero. -/
def Watching (b B k t : Nat) (A x : Int) : Prop :=
  Reverse.Reach b (-A) ((b-1)*k + (A.natAbs+2)) (B-t) ((B : Int)-1-x).toNat

theorem Watching.bounds (watch : Watching b B k t A x)
    (ready : Ready b A K) (order : Exact b B k) (hk : K ≤ k) :
    0 ≤ x ∧ ((B : Int)-1-x).toNat < b^k ∧ Close b B k x := by
  have hb := ready.base
  have lim := Reverse.Reach.bound watch (ready.bound k hk)
  have room := pow_margin (by omega : 2 ≤ b) (Nat.lt_of_lt_of_le ready.pos hk)
  have size := order.lower
  have := Nat.le_mul_of_pos_left k (by omega : 0 < b-1)
  unfold Close
  omega

/-- While the input is below the level the long prefix cancels.
This inequality also covers a negative output. -/
theorem Exact.deficit_step (order : Exact b B k) (hb : 2 ≤ b)
    (early : t < B) (near : B ≤ t+b^k) (pos : 0 ≤ x) (low : x < (B : Int))
    (room : ((B : Int)-1-x).toNat < b^k)
    (step : x + digits b x.toNat + A - digits b t ≤ y) :
    (B : Int)-1-y + digits b (B-1-t) ≤
      (B : Int)-1-x + digits b ((B : Int)-1-x).toNat - A := by
  have clock := order.digits_before hb early near
  have state := order.digits_before hb (t := x.toNat) (by omega) (by omega)
  rw [show B-1-x.toNat = ((B : Int)-1-x).toNat by omega] at state
  omega

private theorem Watching.below (watch : Watching b B k t A x)
    (ready : Ready b A K) (order : Exact b B k) (hk : K ≤ k)
    (early : t < B) (near : B ≤ t+b^k) (low : x < (B : Int))
    (step : x + digits b x.toNat + A - digits b t ≤ y) :
    Watching b B k (t+1) A y := by
  obtain ⟨pos,room,_⟩ := watch.bounds ready order hk
  have hb := ready.base
  have move := order.deficit_step (by omega) early near pos low room step
  unfold Watching at *
  rw [show B-t = B-(t+1)+1 by omega] at watch
  rw [show B-1-t = B-(t+1) by omega] at move
  apply watch.step
  omega

/-- From an input at or above the level, choose the first boundary at
the highest digit where the clock and input differ. Since the old
level was between them, the new order cannot be smaller. -/
theorem Exact.adopt (order : Exact b B k) (hb : 2 ≤ b)
    (early : t < B) (near : B ≤ t+b^k) (above : (B : Int) ≤ x)
    (step : x + digits b x.toNat + A - digits b t ≤ y) :
    ∃ C j, B ≤ C ∧ (C : Int) ≤ x ∧ k ≤ j ∧ Exact b C j ∧ C ≤ t+b^j ∧
      (C : Int)-1-y + digits b (C-1-t) + 2 ≤ ↑((b-1)*j) - A := by
  obtain ⟨j,p,hp,unit,after,close,low,same,paid⟩ := Barrier.highest_boundary hb
    (by omega : t < x.toNat)
  let C := p*b^j
  have next : Exact b C j := ⟨p,hp,unit,rfl⟩
  have larger : k ≤ j := by
    by_cases lt : j < k
    · have dvd := Nat.dvd_trans (Nat.pow_dvd_pow b lt) order.dvd
      have pos : 0 < b^(j+1) := Nat.pow_pos (by omega)
      have strict : t / b^(j+1) < B / b^(j+1) :=
        (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.div_mul_cancel dvd]; exact early)
      rw [same] at strict
      have out := (Nat.div_lt_iff_lt_mul pos).mp strict
      rw [Nat.div_mul_cancel dvd] at out
      omega
    omega
  have ge : B ≤ C := by
    by_cases lt : C < B
    · have dvd := Nat.dvd_trans (Nat.pow_dvd_pow b larger) next.dvd
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub order.dvd dvd)
      change t < C at after
      omega
    omega
  change C ≤ x.toNat at low
  have clock := next.digits_before hb after close
  have budget : digits b C ≤ digits b x.toNat := by
    unfold C
    rwa [digits_shift hb]
  exact ⟨C,j,ge,by omega,larger,next,close,by omega⟩

/-- The level, its order, and the active reverse word are chosen
together. Strictly below the level, keep the same word. Above it, a
new word starts with a bounded deficit. -/
def InWait (b B k P t : Nat) (A x : Int) : Prop :=
  ∃ C j, B ≤ C ∧ C < P ∧ k ≤ j ∧ Exact b C j ∧ C ≤ t+b^j ∧ Watching b C j t A x

theorem InWait.start (order : Exact b B k) (hB : B < P)
    (near : B ≤ t+b^k) (init : (B : Int) ≤ x) :
    InWait b B k P t A x := by
  refine ⟨B,k,Nat.le_refl _,hB,Nat.le_refl _,order,near,?_⟩
  apply Reverse.Reach.start
  omega

theorem InWait.advance (w : InWait b B k P t A x)
    (ready : Ready b A K) (hk : K ≤ k) (early : t < B)
    (step : 0 ≤ x → x < (P : Int) ∧ x + digits b x.toNat + A - digits b t ≤ y) :
    InWait b B k P (t+1) A y := by
  obtain ⟨C,j,ge,small,larger,order,near,watch⟩ := w
  have hj := Nat.le_trans hk larger
  have before := Nat.lt_of_lt_of_le early ge
  have pos := (watch.bounds ready order hj).1
  obtain ⟨top,update⟩ := step pos
  by_cases low : x < (C : Int)
  · exact ⟨C,j,ge,small,larger,order,by omega,
      watch.below ready order hj before near low update⟩
  have hb := ready.base
  obtain ⟨C',j',up,le,big,next,close,loss⟩ :=
    order.adopt (by omega) before near (by omega) update
  refine ⟨C',j',by omega,by omega,by omega,next,by omega,?_⟩
  apply Reverse.Reach.start
  omega

/-- Reach an arbitrary requested clock up to and including B. The
strict upper bound on X is needed only at nonnegative inputs. -/
theorem Ready.wait (ready : Ready b A K) (order : Exact b B k)
    (hk : K ≤ k) (hB : B < P) (near : B ≤ t+b^k) (init : (B : Int) ≤ X t)
    (lo : t ≤ E) (hi : E ≤ B)
    (steps : ∀ r, t ≤ r → r < E → 0 ≤ X r →
      X r < (P : Int) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)) :
    0 ≤ X E ∧ ∃ B' k', B ≤ B' ∧ B' < P ∧ k ≤ k' ∧ Exact b B' k' ∧
      B' ≤ E+b^k' ∧ Close b B' k' (X E) := by
  have all (r : Nat) (start : t ≤ r) (stop : r ≤ E) : InWait b B k P r A (X r) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le start
    induction n with
    | zero => exact InWait.start order hB near init
    | succ n ih =>
      rw [Nat.add_succ]
      exact (ih (by omega) (by omega)).advance ready hk (by omega)
        (steps (t+n) (by omega) (by omega))
  obtain ⟨C,j,up,top,larger,next,close,watch⟩ := all E lo (Nat.le_refl _)
  obtain ⟨pos,_,loss⟩ := watch.bounds ready next (Nat.le_trans hk larger)
  exact ⟨pos,C,j,up,top,larger,next,close,loss⟩

/-- Simultaneous bounds at every clock in a wait. -/
theorem Ready.through (ready : Ready b A K) (order : Exact b B k)
    (hk : K ≤ k) (hB : B < P) (near : B ≤ t+b^k) (init : (B : Int) ≤ X t)
    (hi : E ≤ B)
    (steps : ∀ r, t ≤ r → r < E → 0 ≤ X r →
      X r < (P : Int) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)) :
    ∀ s, t ≤ s → s ≤ E → 0 ≤ X s ∧
      ∃ B' k', B ≤ B' ∧ B' < P ∧ k ≤ k' ∧ Exact b B' k' ∧
        B' ≤ s+b^k' ∧ Close b B' k' (X s) := by
  intro s lt le
  exact ready.wait order hk hB near init lt (Nat.le_trans le hi)
    (fun r hr hr' => steps r hr (Nat.lt_of_lt_of_le hr' le))

/-- A multiple of the stride may have more trailing zeroes than the
stride. In this version the exact order need not be provided. -/
theorem Ready.aligned (ready : Ready b A K) (pos : 0 < B) (aligned : b^k ∣ B)
    (hk : K ≤ k) (hB : B < P) (near : B ≤ t+b^k) (init : (B : Int) ≤ X t)
    (lo : t ≤ E) (hi : E ≤ B)
    (steps : ∀ r, t ≤ r → r < E → 0 ≤ X r →
      X r < (P : Int) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)) :
    0 ≤ X E ∧ ∃ B' k', B ≤ B' ∧ B' < P ∧ k ≤ k' ∧ Exact b B' k' ∧
      B' ≤ E+b^k' ∧ Close b B' k' (X E) := by
  have hb := ready.base
  obtain ⟨j,le,order⟩ := Exact.of_dvd (by omega : 2 ≤ b) pos aligned
  have := Nat.pow_le_pow_right (by omega : 0 < b) le
  obtain ⟨nonneg,C,i,ge,top,large,next,close,loss⟩ :=
    ready.wait order (Nat.le_trans hk le) hB (by omega) init lo hi steps
  exact ⟨nonneg,C,i,ge,top,Nat.le_trans le large,next,close,loss⟩

/-- Below the next radix power, the adopted order must be exactly
`k`. Hence the same deficit cap applies relative to the original B. -/
theorem Ready.same_order (ready : Ready b A K) (order : Exact b B k)
    (hk : K ≤ k) (hB : B < P) (top : P ≤ b^(k+1))
    (near : B ≤ t+b^k) (init : (B : Int) ≤ X t) (lo : t ≤ E) (hi : E ≤ B)
    (steps : ∀ r, t ≤ r → r < E → 0 ≤ X r →
      X r < (P : Int) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)) :
    0 ≤ X E ∧ Close b B k (X E) := by
  obtain ⟨nonneg,C,j,ge,small,larger,next,_,loss⟩ :=
    ready.wait order hk hB near init lo hi steps
  have eq : j = k := by
    by_cases lt : k < j
    · have hb := ready.base
      have le : b^(k+1) ≤ C :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < b) lt) next.lower
      exact False.elim (Nat.not_le_of_gt small (Nat.le_trans top le))
    omega
  subst j
  unfold Close at *
  omega

/-- Waiting through the clock of a one-digit multiple in the top
radix subdivision. -/
theorem Ready.simple (ready : Ready b A K) {j : Nat} (hj : 1 ≤ j) (small : j < b)
    (hk : K ≤ k) (near : j*b^k ≤ t+b^k) (init : ↑(j*b^k : Nat) ≤ X t)
    (lo : t ≤ j*b^k)
    (steps : ∀ r, t ≤ r → r < j*b^k → 0 ≤ X r →
      X r < ↑(b^(k+1) : Nat) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)) :
    0 ≤ X (j*b^k) ∧ Close b (j*b^k) k (X (j*b^k)) := by
  have hB : j*b^k < b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by omega))
  exact ready.same_order (Exact.simple hj small) hk hB (Nat.le_refl _)
    near init lo (Nat.le_refl _) steps

end Classification.General.WaitLevel

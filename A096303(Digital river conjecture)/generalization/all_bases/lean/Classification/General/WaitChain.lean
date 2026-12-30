import Classification.General.WaitLevel

/-!
Successive launches on a fixed aligned grid. When the wait at a level
adopts a higher one, the reverse comparison is retained until the new
deadline. A fresh launch is needed only at the level's own clock.
-/
namespace Classification.General.WaitLevel

variable {b p K P t U E j : Nat} {A : Int} {X : Nat → Int}

def Lower (b P : Nat) (A : Int) (X : Nat → Int) (start stop : Nat) :=
  ∀ r, start ≤ r → r < stop → 0 ≤ X r →
    X r < (P : Int) ∧ X r + digits b (X r).toNat + A - digits b r ≤ X (r+1)

def Land (U B : Nat) (X : Nat → Int) :=
  ∃ t, B ≤ t+U ∧ t ≤ B ∧ (B : Int) ≤ X t

theorem InWait.follow (ready : Ready b A K) (hk : K ≤ p)
    (w : InWait b U p P t A (X t)) (le : t ≤ E) (cap : E ≤ U)
    (steps : Lower b P A X t E) : InWait b U p P E A (X E) := by
  obtain ⟨n,rfl⟩ := Nat.le.dest le
  clear le
  induction n with
  | zero => exact w
  | succ n ih =>
    have prior := ih (by omega) (fun s l h => steps s l (by omega))
    exact prior.advance ready hk (by omega) (steps (t+n) (by omega) (by omega))

theorem Ready.begin (ready : Ready b A K) (hk : K ≤ p)
    (pos : 0 < U) (small : U < P) (aligned : b^p ∣ U)
    (hit : Land (b^p) U X) (steps : Lower b P A X (U-b^p) U) :
    InWait b U p P U A (X U) := by
  obtain ⟨t,near,lt,reached⟩ := hit
  have hb := ready.base
  obtain ⟨k,le,order⟩ := Exact.of_dvd (by omega) pos aligned
  have := Nat.pow_le_pow_right (by omega : 0 < b) le
  have init : InWait b U p P t A (X t) :=
    ⟨U,k,Nat.le_refl _,small,le,order,by omega,Reverse.Reach.start (by omega)⟩
  exact InWait.follow ready hk init lt (Nat.le_refl _) (fun s l h => steps s (by omega) h)

/-- Only a clock which equals the current watched level needs a
launch. If the watched level has increased, keep its reverse history. -/
theorem InWait.next_cell (ready : Ready b A K) (hk : K ≤ p)
    (w : InWait b U p P U A (X U)) (aligned : b^p ∣ U) (room : U+b^p < P)
    (steps : Lower b P A X U (U+b^p))
    (launch : ∀ k, p ≤ k → Exact b U k → Close b U k (X U) →
      Land (b^p) (U+b^p) X) : InWait b (U+b^p) p P (U+b^p) A (X (U+b^p)) := by
  obtain ⟨B,k,ge,top,order,valid,near,watch⟩ := w
  rcases Nat.eq_or_lt_of_le ge with rfl | gt
  · have bp := ready.base
    have up : 0 < b^p := Nat.pow_pos (by omega)
    have close := (watch.bounds ready valid (Nat.le_trans hk order)).2.2
    apply ready.begin hk (by omega)
      room (Nat.dvd_add aligned (Nat.dvd_refl _)) (launch k order valid close)
    simpa only [Nat.add_sub_cancel] using steps
  have wide : U+b^p ≤ B := by
    have d := Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow b order) valid.dvd) aligned
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) d
    omega
  have watching : InWait b (U+b^p) p P U A (X U) :=
    ⟨B,k,wide,top,order,valid,near,watch⟩
  exact InWait.follow ready hk watching (Nat.le_add_right _ _) (Nat.le_refl _) steps

theorem InWait.chain (ready : Ready b A K) (hk : K ≤ p)
    (w : InWait b U p P U A (X U)) (aligned : b^p ∣ U)
    (up : U ≤ E) (last : b^p ∣ E) (room : E < P)
    (steps : Lower b P A X U E)
    (launch : ∀ B k, U ≤ B → B+b^p ≤ E → p ≤ k → Exact b B k →
      Close b B k (X B) → Land (b^p) (B+b^p) X) :
    InWait b E p P E A (X E) := by
  obtain ⟨n,h⟩ := Nat.dvd_sub last aligned
  have he : E = U+n*b^p := by rw [Nat.mul_comm]; omega
  clear up last h
  subst E
  induction n with
  | zero => simpa using w
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at room steps launch ⊢
    have le := Nat.le_add_right U (n*b^p)
    have prev := ih (by omega) (fun s l h => steps s l (by omega))
      (fun B k l h => launch B k l (by omega))
    exact InWait.next_cell ready hk prev (Nat.dvd_add aligned (Nat.dvd_mul_left _ _)) room
      (fun s l => steps s (by omega)) (fun k => launch _ k le (Nat.le_refl _))

theorem InWait.finish (ready : Ready b A K) (hk : K ≤ p)
    (w : InWait b E p P E A (X E)) :
    0 ≤ X E ∧ ∃ B k, E ≤ B ∧ B < P ∧ p ≤ k ∧ Exact b B k ∧ Close b B k (X E) := by
  obtain ⟨B,k,h,small,high,valid,_,watch⟩ := w
  obtain ⟨pos,_,cap⟩ := watch.bounds ready valid (Nat.le_trans hk high)
  exact ⟨pos,B,k,h,small,high,valid,cap⟩

end Classification.General.WaitLevel

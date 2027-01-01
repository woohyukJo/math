import Classification.General.PreBackward

/-!
Cut the final nonnegative portion at the first full two-digit boundary
after the reset. If the reset was already late in its cell, the first
piece is subcritical after removing a time prefix. The remaining
piece has a price strictly below the unit price.
-/
namespace Classification.General.Physical.Pre

open GroupTiming SiteTiming Matched

variable {r : Obstruction.Row} {D : Requests.Data}
  {h g lo hi K q N j B : Nat} {A d a p : Int} {f : Nat → Nat}

def lag (b h : Nat) (d A : Int) := (A-d+1).toNat*b^(h-2)

theorem first_piece (hr : r ∈ Obstruction.rows) (hh : 10 ≤ h)
    (diff : A-d+1 < r.b) (peak : LinearPeak r.b d K (Group r g))
    (after : lag r.b h d A < lo) (le : lo ≤ hi) (stop : hi ≤ r.b^(h-1))
    (run : ExactPortion r.b A lo hi f) (ok : Group r g p)
    (phase : PortionPhase r.b A lo hi f p) : f hi ≤ K*(f lo+1) := by
  have hb := (Obstruction.row_radix hr).1
  let n := (A-d+1).toNat
  have h₀ : 1 ≤ h-1 := by omega
  have fit : n < r.b := by unfold n; omega
  have amount : A-n ≤ d-1 := by unfold n; omega
  have start : n*r.b^(h-1-1) ≤ lo := Nat.le_of_lt after
  have path := drop_top (by omega : 2 ≤ r.b) h₀ run start stop
  have tag := drop_top_phase (by omega : 2 ≤ r.b) h₀ fit run phase le start stop
  have group := rotates_group hr (by omega : 8 ≤ h-1-1) g (n*r.b^(h-1-1))
    (Nat.dvd_mul_left _ _) _ ok
  have h₁ := peak amount (Nat.sub_le_sub_right le _) path group tag
  rwa [drop_eval _ _ start,drop_eval _ _ (Nat.le_trans start le),Nat.sub_zero,Nat.sub_zero] at h₁

def EndBound (r : Obstruction.Row) (g : Nat) (a d : Int) (B N h : Nat) :=
  ∀ {A p : Int} {lo hi : Nat} {f : Nat → Nat},
    A ≤ a-1 → lo ≤ hi → hi ≤ (r.b-1)*r.b^(h-1) → f lo ≤ B*h →
    ExactPortion r.b A lo hi f → Group r g p → PortionPhase r.b A lo hi f p →
      f hi ≤ (a-d).toNat*r.b^(h-1)+N*h

theorem after_piece (hr : r ∈ Obstruction.rows) (hh : 10 ≤ h)
    (cheap : A ≤ a) (tail : EndBound r g a d B N h)
    (after : r.b^(h-1) ≤ lo) (le : lo ≤ hi) (stop : hi ≤ r.b^h)
    (height : f lo ≤ B*h) (run : ExactPortion r.b A lo hi f) (ok : Group r g p)
    (phase : PortionPhase r.b A lo hi f p) :
    f hi ≤ (a-d).toNat*r.b^(h-1)+N*h := by
  have hb := (Obstruction.row_radix hr).1
  have base : 2 ≤ r.b := by omega
  have start : 1*r.b^(h-1) ≤ lo := by simpa using after
  have path := drop_top base (by omega) run start stop
  have tag := drop_top_phase base (by omega) (by omega) run phase le start stop
  have group := rotates_group hr (by omega : 8 ≤ h-1) g (1*r.b^(h-1))
    (Nat.dvd_mul_left _ _) _ ok
  have upper : hi-1*r.b^(h-1) ≤ (r.b-1)*r.b^(h-1) := by
    have width : (r.b-1)*r.b^(h-1) + r.b^(h-1) = r.b^h := by
      rw [← Nat.succ_mul,show (r.b-1).succ=r.b by omega,← Nat.pow_succ',
        show (h-1).succ=h by omega]
    omega
  have init : drop (1*r.b^(h-1)) 0 f (lo-1*r.b^(h-1)) ≤ B*h := by
    rwa [drop_eval _ _ start,Nat.sub_zero]
  have h₁ := tail (by omega : A - ↑(1:Nat) ≤ a-1) (Nat.sub_le_sub_right le _) upper
    init path group tag
  rwa [drop_eval _ _ (Nat.le_trans start le),Nat.sub_zero] at h₁

def input (b K : Nat) := b+K*(b+1)

/-- The last positive portion may start after the cut. In this case
no bound on the depth at the cut itself is required. -/
theorem pieces (hr : r ∈ Obstruction.rows) (hh : 10 ≤ h)
    (diff : A-d+1 < r.b) (cheap : A ≤ a) (peak : LinearPeak r.b d K (Group r g))
    (tail : EndBound r g a d (input r.b K) N h)
    (after : lag r.b h d A < lo) (le : lo ≤ hi)
    (long : r.b^(h-1) ≤ hi) (stop : hi ≤ r.b^h)
    (init : f lo ≤ r.b*h) (run : ExactPortion r.b A lo hi f)
    (ok : Group r g p) (phase : PortionPhase r.b A lo hi f p) :
    f hi ≤ (a-d).toNat*r.b^(h-1)+N*h := by
  by_cases late : r.b^(h-1) ≤ lo
  · have bound : f lo ≤ input r.b K*h := by
      unfold input
      rw [Nat.add_mul]
      omega
    exact after_piece hr hh cheap tail late le stop bound run ok phase
  have short : lo ≤ r.b^(h-1) := by omega
  have first := first_piece hr hh diff peak after short (Nat.le_refl _)
    (run.restrict (Nat.le_refl _) long) ok (phase.restrict (Nat.le_refl _) long)
  have bound : f (r.b^(h-1)) ≤ input r.b K*h := by
    have size := Nat.mul_le_mul_left K (show f lo+1 ≤ (r.b+1)*h by rw [Nat.succ_mul]; omega)
    unfold input
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  exact after_piece hr hh cheap tail (Nat.le_refl _) long stop bound
    (run.restrict short (Nat.le_refl _)) ok (phase.restrict short (Nat.le_refl _))

end Classification.General.Physical.Pre

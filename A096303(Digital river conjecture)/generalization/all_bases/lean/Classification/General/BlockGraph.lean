import Classification.General.OrderedPath

/-!
The forward graph of BlockPotentials §1. A price is an integer in units
of 1/S. At an interior slot the potential is the remaining target after
subtracting all future payments in the current clock row up to first exit.
The certificate uses only finitely many row offsets.
-/

namespace Classification.General.Block

open Mass OrderedCharge

structure Data where
  k : Nat
  W : Nat
  S : Nat
  C : Nat
  cut : Nat
  table : Nat → Nat → Nat
  price : Int → Nat

def Data.size (D : Data) (b : Nat) := b^D.k
def Data.low (D : Data) (b : Nat) := (D.k+8)*(b-1)
def Data.high (D : Data) (b : Nat) := (D.k+9)*(b-1)

def Data.pay (D : Data) (b : Nat) (e : Int) :=
  if e ≤ -(D.cut : Int) then D.C else if e ≤ (D.high b : Int) then D.price e else 0

def trial (b u x : Nat) (δ : Int) := (x : Int) + digits b x + δ - u

def advance (r : Obstruction.Row) (i : Nat) := (i+1)%r.ell

/-- In a b-clock row the suffix digit sum is exactly its slot. -/
def remaining (r : Obstruction.Row) (D : Data) (δ : Int) : Nat → Nat → Nat → Nat
  | 0, x, i => D.table x i
  | n+1, x, i =>
    let u := r.b-(n+1)
    let y := trial r.b u x δ
    let target := if y < 0 then 0 else if ↑(D.size r.b) ≤ y then D.C
      else remaining r D δ n y.toNat (advance r i)
    target - D.pay r.b (u-δ)

def internal (r : Obstruction.Row) (D : Data) (δ : Int) (u x i : Nat) :=
  if u = 0 then D.table x i else remaining r D δ (r.b-u) x i

/-- Group restriction at a word boundary. Without a divisibility relation
    the check covers all phases, as in the unrestricted graph. -/
def Slot (r : Obstruction.Row) (g i u : Nat) :=
  r.groups ∣ r.b → i%r.groups = (g+u)%r.groups

def Legal (r : Obstruction.Row) (x i u : Nat) (δ : Int) :=
  ((x : Int) + δ - u - 1) % ↑(r.b-1) = ↑(2^i*r.x % (r.b-1) : Nat)

structure Graph (r : Obstruction.Row) (g : Nat) (D : Data) : Prop where
  base : 11 ≤ r.b
  period : 0 < r.ell
  order : 0 < D.k
  width : 0 < D.W ∧ D.W < D.size r.b
  units : 0 < D.S
  cap : 0 < D.C
  cut : Quote (weight r.b) D.C D.S (-↑D.cut)
  prices : ∀ e : Int, -(D.cut : Int) < e → e ≤ D.high r.b →
    Quote (weight r.b) (D.price e) D.S e
  bound : ∀ x < D.size r.b, ∀ i < r.ell, D.table x i ≤ D.C
  zero : ∀ x < D.W, ∀ i < r.ell, D.table x i = 0
  free : ∀ x < D.size r.b, ∀ y, y + r.b*(8*(r.b-1)) ≤ x →
    ∀ i < r.ell, ∀ j < r.ell, D.table y j ≤ D.table x i
  edge : ∀ u < r.b, ∀ x < D.size r.b, u = 0 ∨ x < D.W → ∀ i < r.ell,
    Slot r g i u → ∀ δ : Int, -↑(D.low r.b) ≤ δ → δ < (D.cut : Int)+u →
    Legal r x i u δ → remaining r D δ (r.b-u) x i ≤ D.table x i

variable {r : Obstruction.Row} {g u x i n : Nat} {D : Data} {δ : Int}

theorem Graph.valid (G : Graph r g D) : (weight r.b).Valid :=
  OrderedCharge.valid (Nat.le_trans (by decide) G.base)

theorem Graph.payment (G : Graph r g D) (e : Int) :
    Quote (weight r.b) (D.pay r.b e) D.S e := by
  rw [Data.pay]
  split
  · next low => exact Quote.lower G.valid G.cut low
  split
  · next no high => exact G.prices e (by omega) high
  simp [Quote, Compare]

theorem Graph.next (G : Graph r g D) (i : Nat) : advance r i < r.ell :=
  Nat.mod_lt _ G.period

theorem Graph.remaining_le (G : Graph r g D) (hx : x < D.size r.b) (hi : i < r.ell)
    (δ : Int) (n : Nat) : remaining r D δ n x i ≤ D.C := by
  induction n generalizing x i with
  | zero => exact G.bound x hx i hi
  | succ n ih =>
    rw [remaining]
    apply Nat.le_trans (Nat.sub_le _ _)
    split
    · exact Nat.zero_le _
    split
    · exact Nat.le_refl _
    exact ih (by omega) (G.next _)

theorem Graph.internal_le (G : Graph r g D) (hx : x < D.size r.b) (hi : i < r.ell)
    (δ : Int) (u : Nat) : internal r D δ u x i ≤ D.C := by
  rw [internal]
  split
  · exact G.bound x hx i hi
  · exact G.remaining_le hx hi _ _

/-- Below the search range the motion either exits at the bottom or
    loses at least 8(b−1) at each remaining step. -/
theorem Graph.negative (G : Graph r g D) (low : δ < -↑(D.low r.b))
    (hx : x < D.size r.b) (hi : i < r.ell) (n : Nat) :
    remaining r D δ n x i = 0 ∨
    ∃ y j, j < r.ell ∧ y+n*(8*(r.b-1)) ≤ x ∧ remaining r D δ n x i ≤ D.table y j := by
  induction n generalizing x i with
  | zero => exact .inr ⟨x, i, hi, by simp, Nat.le_refl _⟩
  | succ n ih =>
    let u := r.b-(n+1)
    let y := trial r.b u x δ
    have hb := G.base
    have count := digits_power_bound (by omega : 2 ≤ r.b) (show x < r.b^D.k from hx)
    have fall : y+↑(8*(r.b-1) : Nat) < x := by
      unfold Data.low at low
      rw [Nat.add_mul, Nat.mul_comm D.k] at low
      unfold y trial
      omega
    rw [remaining]
    by_cases neg : y < 0
    · left
      rw [if_pos neg]
      exact Nat.zero_sub _
    have upper : ¬↑(D.size r.b) ≤ y := by omega
    rw [if_neg neg, if_neg upper]
    rcases ih (x := y.toNat) (by omega) (G.next i) with eq | ⟨v, j, hj, bound, le⟩
    · exact .inl (by rw [eq, Nat.zero_sub])
    · exact .inr ⟨v, j, hj, by rw [Nat.succ_mul]; omega, Nat.le_trans (Nat.sub_le _ _) le⟩

/-- Target before paying for the current step. At the end of a word
    this is the next table entry, independent of the new high clock digit. -/
def target (r : Obstruction.Row) (D : Data) (δ : Int) (u x i : Nat) :=
  let y := trial r.b u x δ
  if y < 0 then 0 else if ↑(D.size r.b) ≤ y then D.C
    else remaining r D δ (r.b-(u+1)) y.toNat (advance r i)

theorem remaining_step (hu : u < r.b) :
    remaining r D δ (r.b-u) x i =
      target r D δ u x i - D.pay r.b (u-δ) := by
  rw [show r.b-u = r.b-(u+1)+1 by omega, remaining,
    show r.b-(r.b-(u+1)+1) = u by omega]
  rfl

theorem Graph.target_le (G : Graph r g D) (δ : Int) (u x i : Nat) :
    target r D δ u x i ≤ D.C := by
  unfold target
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  exact G.remaining_le (by omega) (G.next _) _ _

theorem Graph.all_edges (G : Graph r g D) (hu : u < r.b) (hx : x < D.size r.b)
    (start : u = 0 ∨ x < D.W) (hi : i < r.ell)
    (slot : Slot r g i u) (legal : Legal r x i u δ) :
    remaining r D δ (r.b-u) x i ≤ D.table x i := by
  by_cases low : δ < -↑(D.low r.b)
  · rcases G.negative low hx hi (r.b-u) with eq | ⟨y, j, hj, bound, le⟩
    · rw [eq]; exact Nat.zero_le _
    apply Nat.le_trans le
    rcases start with rfl | small
    · exact G.free x hx y bound i hi j hj
    · rw [G.zero y (by omega) j hj]
      exact Nat.zero_le _
  by_cases high : (D.cut : Int)+u ≤ δ
  · rw [remaining_step hu, Data.pay, if_pos (by omega : ↑u-δ ≤ -(D.cut : Int)),
      Nat.sub_eq_zero_of_le (G.target_le _ _ _ _)]
    exact Nat.zero_le _
  exact G.edge u hu x hx start i hi slot δ (by omega) (by omega) legal

theorem Graph.fresh (G : Graph r g D) (hu : u < r.b) (hx : x < D.W)
    (hi : i < r.ell) (slot : Slot r g i u) (legal : Legal r x i u δ) :
    internal r D δ u x i = 0 := by
  have zero := G.zero x hx i hi
  rw [internal]
  split
  · exact zero
  · exact Nat.eq_zero_of_le_zero (Nat.le_trans
      (G.all_edges hu (Nat.lt_trans hx G.width.2) (.inr hx) hi slot legal) (Nat.le_of_eq zero))

theorem Graph.local_step (G : Graph r g D) (hu : u < r.b) (hx : x < D.size r.b)
    (hi : i < r.ell) (slot : Slot r g i u) (legal : Legal r x i u δ) :
    target r D δ u x i ≤ internal r D δ u x i + D.pay r.b (u-δ) := by
  apply Nat.sub_le_iff_le_add.mp
  rw [← remaining_step hu, internal]
  split
  · next first => exact G.all_edges hu hx (.inl first) hi slot legal
  · exact Nat.le_refl _

end Classification.General.Block

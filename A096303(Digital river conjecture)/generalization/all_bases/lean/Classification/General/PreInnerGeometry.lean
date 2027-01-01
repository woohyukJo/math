import Classification.General.ReverseChart
import Classification.General.InverseHit
import Classification.General.Alignment

/-!
Absolute signed clocks in the inner cell of FastPlacement §2.
Before the first hold, the clock starts at row minus one. The depth is
negative on entry. Its normalization becomes periodic after the power of
two in the digit modulus has been absorbed, even if the entry was not
already on a cycle.
-/
namespace Classification.General.PreInner

variable {b m α n S H c lo hi t x F q : Nat} {A : Int}

private theorem neg_mod {D a d : Nat} (he : a % D = d % D) :
    (-(a : Int)) % ↑D = (-(d : Int)) % ↑D := by
  have hp : (a : Int) % ↑D = (d : Int) % ↑D := by
    rw [← Int.ofNat_emod, ← Int.ofNat_emod, he]
  rw [← Int.neg_one_mul, ← Int.neg_one_mul (d : Int), Int.mul_emod, hp, ← Int.mul_emod]

private theorem neg_live (hm : m%2 = 1) (hx : x%m ≠ 0) (t : Nat) :
    (-↑(2^t*x : Nat) : Int) % ↑m ≠ 0 := by
  intro h
  have hd := Int.ofNat_dvd.mp (Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero h))
  have hc := odd_pow_two_cancel (t := t) (x := x) (y := 0) hm
    (by rw [Nat.mul_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hd)
  exact hx (by simpa using hc)

private theorem pow_period (fac : b-1 = 2^α*m) (hq : ∀ z : Nat, 2^q*z % m = z % m)
    (ht : α ≤ t) (x k : Nat) : 2^(t+q*k)*x % (b-1) = 2^t*x % (b-1) := by
  obtain ⟨j,rfl⟩ := Nat.le.dest ht
  rw [fac, Nat.add_assoc, Nat.pow_add 2 α, Nat.pow_add 2 α, Nat.mul_assoc, Nat.mul_assoc,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, return_add (hq x)]

private theorem pow_neg (a t : Nat) :
    (2 : Int)^t * (-↑a) = -↑(2^t*a : Nat) := by
  rw [Int.mul_neg, Int.ofNat_mul, Int.natCast_pow]
  rfl

/-- The normalized phase is tied to the absolute clock, not elapsed time. -/
theorem periodic_phase (fac : b-1 = 2^α*m) (hm : m%2=1) (hx : x%m ≠ 0) (lo : Nat) :
    ∃ p : Int, Projection.StableNonzero b p ∧
      ∀ t ≥ lo+α, (-↑(2^(t-lo)*x : Nat) : Int) % ↑(b-1) =
        ((2 : Int)^t*p) % ↑(b-1) := by
  have hd : m ∣ b-1 := ⟨2^α, by rw [fac, Nat.mul_comm]⟩
  obtain ⟨q,hq,_,per⟩ := uniform_period hm
  let e := q*(lo+α)-lo
  have big := Nat.le_mul_of_pos_left (lo+α) hq
  have he : α ≤ e := by unfold e; omega
  refine ⟨-↑(2^e*x : Nat), ⟨?_, q, hq, ?_⟩, ?_⟩
  · intro hz
    apply neg_live hm hx e
    rw [← Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr hd), hz, Int.zero_emod]
  · rw [pow_neg, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
    apply neg_mod
    simpa only [Nat.mul_one] using pow_period fac per he x 1
  · intro t ht
    rw [pow_neg, ← Nat.mul_assoc, ← Nat.pow_add,
      show t+e = t-lo+q*(lo+α) by unfold e; omega]
    exact neg_mod (pow_period fac per (by omega : α ≤ t-lo) x _).symm

/-- The uninterrupted clock gives the true depth through the first
crossing output. No rule is asserted after this output. -/
def depth (b c S lo x t : Nat) : Int :=
  ↑((t+1)*S) - 1 - ↑(term b c x (t-lo))

theorem depth_entry (b c S lo y : Nat) :
    depth b c S lo ((lo+1)*S+y) lo = -1-↑y := by
  rw [depth, Nat.sub_self, term]
  omega

theorem position {t : Nat} (hu : depth b c S lo x t < S) :
    Chart.position S ⟨t,depth b c S lo x t⟩ = term b c x (t-lo) := by
  have h := Chart.position_cast (s := ⟨t,depth b c S lo x t⟩) hu
  unfold Chart.coord at h
  dsimp only at h
  have he : depth b c S lo x t = ↑((t+1)*S) - 1 - ↑(term b c x (t-lo)) := rfl
  omega

variable (C : Chart b n S H c A)
include C

theorem update (hl : lo ≤ t) (low : -(S : Int) ≤ depth b c S lo x t)
    (hu : depth b c S lo x t < S) :
    depth b c S lo x (t+1) = Chart.raw b H A ⟨t,depth b c S lo x t⟩ := by
  have he := C.step_raw (s := ⟨t,depth b c S lo x t⟩) low hu
  rw [position hu] at he
  change (step b c (term b c x (t-lo)) : Int) =
    ↑((t+1+1)*S) - 1 - Chart.raw b H A ⟨t,depth b c S lo x t⟩ at he
  rw [depth, show t+1-lo = t-lo+1 by omega, term]
  omega

theorem phase (hu : depth b c S lo x t < S) :
    Chart.phase A ⟨t,depth b c S lo x t⟩ % ↑(b-1) =
      (-↑(2^(t-lo)*(x+c) : Nat) : Int) % ↑(b-1) := by
  rw [C.local_phase (s := ⟨t,depth b c S lo x t⟩) hu, position hu]
  exact neg_mod (shifted (Nat.le_trans (by decide) C.base) _ _ _)

theorem live (hd : m ∣ b-1) (hm : m%2=1) (hx : (x+c)%m ≠ 0)
    (hu : depth b c S lo x t < S) :
    Chart.phase A ⟨t,depth b c S lo x t⟩ % ↑m ≠ 0 := by
  rw [← Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr hd), phase C hu,
      Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr hd)]
  exact neg_live hm hx _

theorem floor (hF : (H : Int)-A ≤ F) (safe : F+F ≤ S)
    (rev : Reverse.Bounded b (-A) F (F+F))
    (start : -1-(F : Int) ≤ depth b c S lo x lo)
    (time : hi < S) (below : ∀ t, lo ≤ t → t ≤ hi → depth b c S lo x t < S)
    (hl : lo ≤ hi) :
    -↑(F+F) ≤ depth b c S lo x hi := by
  have key (t : Nat) (h : lo ≤ t) (u : t ≤ hi) :
      Reverse.Reach b (-A) F (S-1-t) (Chart.deficit ⟨t, depth b c S lo x t⟩) := by
    obtain ⟨i,rfl⟩ := Nat.le.dest h
    clear h
    induction i with
    | zero =>
      apply Reverse.Reach.start
      simp only [Chart.deficit, Nat.add_zero]
      omega
    | succ j ih =>
      let i := lo+j
      have h : lo ≤ i := Nat.le_add_right lo _
      change i+1 ≤ hi at u
      have prev : Reverse.Reach b (-A) F (S-1-i)
          (Chart.deficit ⟨i, depth b c S lo x i⟩) := ih (Nat.le_of_succ_le u)
      have low := (Chart.deficit_lt_iff.mp (prev.bound rev)).1
      have valid : Chart.Valid S ⟨i,depth b c S lo x i⟩ := by
        refine ⟨?_, below i h (by omega), ?_⟩
        · dsimp only at low ⊢
          omega
        · simp only [Chart.cell]
          split <;> omega
      have next := C.advance_reach valid hF (by omega : -A ≤ -A) prev
      have no : ¬ Chart.Holds b S H A ⟨i,depth b c S lo x i⟩ := by
        unfold Chart.Holds
        rw [← update C h valid.lower valid.upper]
        exact Int.not_le.mpr (below (i+1) (by omega) u)
      rw [Chart.ordinary no, ← update C h valid.lower valid.upper] at next
      exact next
  exact (Chart.deficit_lt_iff.mp ((key _ hl (Nat.le_refl _)).bound rev)).1

end Classification.General.PreInner

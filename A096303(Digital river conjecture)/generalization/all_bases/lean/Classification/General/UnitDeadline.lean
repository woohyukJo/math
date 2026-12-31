import Classification.General.UnitMargin
import Classification.General.WideHalf

/-!
An explicit, order-uniform deadline for the 29 marked groups.
The initial cap max(16D,(n+1)D) is the early input to the order-n
transfer. Here n=k+3 and the first forbidden target is b^n.
-/
namespace Classification.General.UnitPrice
open Mass OrderedCharge Matched

variable {b k n j e y lo hi : Nat} {c p : Int} {r : Obstruction.Row}
  {D : OrderedCharge.Data} {f : Nat → Nat}

theorem finish (cert : Certificate r.b (cycle r) D) (hit : r.b^(n+1) ≤ y) :
    D.S*kept (weight r.b) r.b D.A n ≤ OrderedCharge.potential r D n e hi y := by
  have fit : r.b^n ≤ y/r.b := by
    rw [Nat.le_div_iff_mul_le (by have := cert.base; omega : 0 < r.b),← Nat.pow_succ]
    exact hit
  rw [kept,← integral_full cert.units]
  exact integral_mono _ _ _ _ _ (Nat.le_trans (Nat.mul_le_mul_right D.S fit)
    (Nat.le_add_right _ _))

theorem unpayable (hr : r ∈ Obstruction.rows) (cert : Certificate r.b (cycle r) D)
    (cheap : c+j ≤ (D.p : Int)) (margin : Margin r.b D.A j)
    (order : lo ≤ hi) (stop : hi ≤ r.b^(k+2)+r.b^(k+1))
    (fit : f lo/r.b+D.M ≤ r.b^k)
    (seg : BeforeTop r.b c (r.b^(k+3)) lo hi f)
    (phase : PortionPhase r.b c lo hi f ↑(2^e*r.x : Nat)) :
    f hi < r.b^(k+3) := by
  have hb := cert.base
  have hp : 0 < r.b := by omega
  have base : 2 ≤ r.b := by omega
  let z := weight r.b
  let G := geom z r.b
  let T := r.b^(r.b-1)
  have pos : 0 < D.A := by
    have := cert.shifts.1
    rw [Data.A,cert.split]
    split <;> omega
  have up : r.b*T ≤ 2*G := by
    have := heavy hb
    unfold T G z
    omega
  have cut := budget_gap hp margin (retained hb pos (k+2)) (start_cost up k)
    (time_cost up (k+1))
  have size := Nat.pow_le_pow_right hp (by omega : k ≤ k+2)
  have left := cert.start (e:=e) (lo:=lo) hr (Nat.le_trans fit size)
  have mass := cumulative_mono (valid base) hp fit size
  rw [initial base] at mass
  have bound := Nat.le_trans left (Nat.mul_le_mul_left _ mass)
  have path := travel (k:=k+1) hr cert cheap order stop seg phase
  dsimp only at path
  apply Nat.lt_of_not_ge
  intro hit
  have right := finish (e:=e) (hi:=hi) (n:=k+2) cert hit
  have short := Nat.le_trans (Nat.mul_le_mul_left (r.b^j) right)
    (Nat.le_trans path (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _))
  apply Nat.not_le_of_gt cut
  apply Nat.le_of_mul_le_mul_left _ cert.units
  rw [Nat.mul_add,Nat.mul_left_comm D.S (r.b^j),Nat.mul_left_comm D.S (r.b^j),
    ← Nat.mul_assoc D.S ((r.b-1)^j),Nat.mul_comm D.S ((r.b-1)^j)]
  exact short

def cap (b n : Nat) := (b-1)*max 16 n

theorem initial_fit (hb : 43 ≤ b) (k : Nat) (hk : 4 ≤ k) (small : y ≤ cap b (k+4))
    {M : Nat} (hm : M ≤ 9) : y/b + M ≤ b^k := by
  have div : y/b ≤ max 16 (k+4) := by
    have bound : y ≤ b*max 16 (k+4) :=
      Nat.le_trans small (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le y b) bound) (by omega)
  have room (i : Nat) : i+30 ≤ b^(i+1) := by
    induction i with
    | zero => simp; omega
    | succ i ih =>
      have := Nat.mul_le_mul_left (b^(i+1)) (by omega : 2 ≤ b)
      rw [Nat.pow_succ]
      omega
  have := room (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  omega

theorem deadline {g : Nat} (hr : r ∈ Obstruction.rows) (hb : 43 ≤ r.b)
    (price : Priced r c) (deep : 7 ≤ n)
    (order : lo ≤ hi) (stop : hi ≤ r.b^(n-1)+r.b^(n-2))
    (init : f lo ≤ cap r.b (n+1)) (path : ExactPortion r.b c lo hi f)
    (ok : Group r g p) (phase : PortionPhase r.b c lo hi f p) :
    f hi < r.b^n := by
  obtain ⟨D,j,cert,low,margin⟩ := price
  obtain ⟨e,_,rfl⟩ := ok
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
  rw [Nat.add_comm 3 k] at deep init stop ⊢
  have bound := initial_fit hb k (by omega) init cert.shifts.2
  have small : f lo < r.b^(k+3) := by
    have pos : 0 < r.b := by omega
    rw [Nat.pow_succ r.b (k+2)]
    apply (Nat.div_lt_iff_lt_mul pos).mp
    exact Nat.lt_of_le_of_lt (by omega : f lo/r.b ≤ r.b^k)
      (by have := WidePrice.double_lt (by omega : 3 ≤ r.b) k
          have : 2*r.b^(k+1) < r.b^(k+2) := WidePrice.double_lt (by omega) (k+1)
          omega)
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,l,u,h,under⟩ := WidePrice.crossing order small hit
  rw [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega] at stop
  exact Nat.not_lt.mpr h (unpayable hr cert low margin (Nat.le_of_lt l)
    (Nat.le_trans u stop) bound ⟨path.restrict (Nat.le_refl _) u,under⟩
    (phase.restrict (Nat.le_refl _) u))

open Physical Physical.Post Launch OrderedCharge.Batch

/-- All indicated order-n tests on one marked group. -/
def Deadlines (r : Obstruction.Row) (d : Int) (g : Nat) :=
  ∀ {n lo hi : Nat} {f : Nat → Nat} {p : Int}, 7 ≤ n →
    lo ≤ hi → hi ≤ r.b^(n-1)+r.b^(n-2) → f lo ≤ cap r.b (n+1) →
    ExactPortion r.b d lo hi f → Group r g p → PortionPhase r.b d lo hi f p → f hi < r.b^n

theorem requested (large : Verified largeJobs) {data : Requests.Data} {i : Nat}
    (mem : (r,data) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth data (next r i) = 3) : Deadlines r (data.C-1) (next r i) :=
  fun {_ _ _ _ _} => deadline (row mem) (wide_facts mem hi use width).1
    (cover large mem hi use width)

end Classification.General.UnitPrice

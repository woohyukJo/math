import Classification.General.PreRoute
import Classification.General.PreScale

/-!
Translate a signed comparison at the first full clock boundary after
the hold. The remaining launch is ordinary up to any first negative
value. Losing one full leading cell in the endpoint estimate is harmless.
-/
namespace Classification.General.Physical.Pre

open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data} {h j q i T U v : Nat} {X : Nat → Int}

/-- This launch condition is tested on integer positions v. The same
exceptional set must work for every large power, for all active groups
and all the finitely many boosted prices. -/
def GoodStart (r : Obstruction.Row) (D : Requests.Data) (U v : Nat) :=
  ∀ i < r.groups, ∀ m n d : Nat, unitAt r D i + m < D.C →
    m < d → d ≤ r.b → U*(v+1) ≤ r.b^n →
    ∀ f : Nat → Int, f 0 = v →
      Admissible r.b (unitAt r D i + m) (Group r i) 0 (f 0) →
      (∀ t, t < d*r.b^n → 0 ≤ f t →
        f (t+1) = Chart.positive r.b (unitAt r D i + m) t (f t).toNat) →
      ↑((d-m-1)*r.b^n : Nat) ≤ f (d*r.b^n)+1

def Typical (r : Obstruction.Row) (D : Requests.Data) :=
  ∃ U, HeightRows.Negligible r.b (fun v => ¬ GoodStart r D U v)

def cut (b h q : Nat) := (q+1)*b^(h-1)

theorem cut_phase (hr : r ∈ Obstruction.rows) (hh : 9 ≤ h)
    (room : q+1 < r.b) (start : T ≤ cut r.b h q)
    (run : Free r.b h (D.C+j) (Group r i) X T (r.b^h)) :
    Admissible r.b (D.C+j-↑(q+1:Nat)) (Group r i) 0 (X (cut r.b h q)) := by
  have hb := (Obstruction.row_radix hr).1
  have base : 2 ≤ r.b := by omega
  have stop : cut r.b h q+0 ≤ r.b^h := by
    unfold cut
    rw [Nat.add_zero]
    have full := Nat.mul_le_mul_right (r.b^(h-1)) (Nat.le_of_lt room)
    rwa [← Nat.pow_succ',show (h-1).succ=h by omega] at full
  have ht : r.b^(h-1) ∣ cut r.b h q := Nat.dvd_mul_left _ _
  have localTag := run.normal (B:=0) base ht (rotates_group hr (by omega) _)
    (Nat.le_trans start (Nat.le_refl _)) stop
  rw [coefficient,digits_zero,Int.ofNat_zero,Int.add_zero,localState,Int.ofNat_zero,
    Int.sub_zero,Nat.add_zero,cut,digits_shift base,digits_small base _ room] at localTag
  exact localTag

theorem cut_step (hr : r ∈ Obstruction.rows) (hh : 1 ≤ h)
    (start : T ≤ cut r.b h q)
    (run : Free r.b h (D.C+j) (Group r i) X T (r.b^h))
    (t : Nat) (endAt : cut r.b h q+t < r.b^h) (pos : 0 ≤ X (cut r.b h q+t)) :
    X (cut r.b h q+(t+1)) =
      Chart.positive r.b (D.C+j-↑(q+1:Nat)) t (X (cut r.b h q+t)).toNat := by
  have hb := (Obstruction.row_radix hr).1
  have step := run.steps _ (Nat.le_trans start (Nat.le_add_right _ _)) endAt
  simp only [Chart.raw,if_pos pos,Chart.positive] at step
  rw [← Nat.add_assoc,step,Chart.positive]
  rw [cut,digits_top (by omega : 2 ≤ r.b) hh endAt]
  omega

theorem release_of_start (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (hh : 9 ≤ h) (hi : i < r.groups) (hj : j ≤ r.J) (order : j ≤ q)
    (early : unitAt r D i < D.C+j-q) (start : T ≤ cut r.b h q)
    (run : Free r.b h (D.C+j) (Group r i) X T (r.b^h))
    (state : X (cut r.b h q) = v) (good : GoodStart r D U v) (size : U*(v+1) ≤ r.b^(h-1)) :
    ↑(r.b^h : Nat) ≤ X (r.b^h)+1+↑(releaseWidth D j*r.b^(h-1) : Nat) := by
  have floor := min_le_floor cov hi
  have a := (unit_spec cov hi).1
  have width : (r.J:Int)+D.C-D.floorMin+2 ≤ r.b := cov.shape.2.2.2.2.2.2.2.2.2
  let m := (D.C+j-↑(q+1:Nat)-unitAt r D i).toNat
  let d := r.b-(q+1)
  have price : unitAt r D i + m = D.C+j-↑(q+1:Nat) := by unfold m; omega
  have room : q+1 < r.b := by omega
  have fit : m < d := by unfold d; omega
  have full : cut r.b h q+d*r.b^(h-1)=r.b^h := by
    rw [cut,← Nat.add_mul,show q+1+d=r.b by unfold d; omega,← Nat.pow_succ',
      show (h-1).succ=h by omega]
  let f := fun t => X (cut r.b h q+t)
  have tag := cut_phase hr hh room start run
  rw [← price] at tag
  have result := good i hi m (h-1) d (by omega) fit (by unfold d;omega) size f state tag
    (fun t stop pos => by rw [price];exact cut_step hr (by omega) start run t (by omega) pos)
  unfold f at result
  rw [full] at result
  have enough : r.b ≤ d-m-1+releaseWidth D j := by unfold d releaseWidth; omega
  have limit := Nat.mul_le_mul_right (r.b^(h-1)) enough
  rw [← Nat.pow_succ',show (h-1).succ=h by omega,Nat.add_mul] at limit
  omega

end Classification.General.Physical.Pre

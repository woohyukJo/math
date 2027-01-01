import Classification.General.PreRestart

/-!
The shifts only have to cover the start of the first full cell. An
interval bound on their magnitude gives the required power clearance
uniformly over all release positions in the strip.
-/
namespace Classification.General.Physical.Pre
open HeightRows Launch Matched SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b c H h j q i e m v U : Nat} {δ : Int} {moves : List Int}

/-- A single list works throughout one strip, for all coefficient and
phase choices. It is allowed to depend on the inner scale H. -/
def Offsets (r : Obstruction.Row) (D : Requests.Data) (h : Nat) (moves : List Int) :=
  ∀ i < r.groups, Pass r D i → ∀ j q T, 3 ≤ j → j ≤ r.J → j ≤ q → q < r.b →
    Inside r D h j q T → unitAt r D (Obstruction.nextGroup r.table i) < D.C+j-q →
    ∀ X, Free r.b h (D.C+j) (Group r (Obstruction.nextGroup r.table i))
      X T (r.b^h) → 0 ≤ X T → X T ≤ (resetHeight r D j h : Int) →
      ∃ δ ∈ moves, 0 ≤ X (cut r.b h q) ∧ X (cut r.b h q) = ↑((r.b-1)*h : Nat)+δ

def BoundedOffsets (r : Obstruction.Row) (D : Requests.Data) :=
  ∃ N c L : Nat, ∀ l H, L ≤ l → L ≤ H → Scale.Good r.b l H →
    ∃ moves : List Int, moves.length ≤ N ∧
      (∀ δ ∈ moves, δ.natAbs ≤ r.b^(H+c)) ∧
      ∀ h, Scale.Strip r.b H h → Offsets r D h moves

theorem Scale.Strip.weight (strip : Scale.Strip b H h) (hb : 128 ≤ b) :
    b^H ≤ (b-1)*h := by
  have lower := strip.balance
  have upper := strip.upper
  have big := Nat.mul_le_mul_right (b^H) (show 2 ≤ b-4 by omega)
  unfold Scale.level at lower
  omega

theorem shift_bound (hb : 128 ≤ b) (U c : Nat) :
    ∃ L, ∀ H h, L ≤ H → Scale.Strip b H h → ∀ δ : Int, δ.natAbs ≤ b^(H+c) →
      U*(translated (b-1) δ h+1) ≤ b^(h-1) := by
  let K := (1+b^c)*(b-1)
  have base : 2 ≤ b := by omega
  obtain ⟨L,big⟩ := affine_pow base (U*K) (U*(K+1))
  refine ⟨L+1,?_⟩
  intro H h large strip δ small
  have width := strip.after
  have dom := strip.weight hb
  have cost := Nat.mul_le_mul_left (b^c) dom
  rw [Nat.pow_add,Nat.mul_comm (b^H)] at small
  have cap : translated (b-1) δ h ≤ K*h := by
    have := Int.le_natAbs (a:=δ)
    unfold translated K
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    omega
  have full : K*h+1 = K*(h-1)+(K+1) := by
    rw [← Nat.add_assoc,← Nat.mul_succ,show (h-1).succ=h by omega]
  apply Nat.le_trans (Nat.mul_le_mul_left U (Nat.add_le_add_right cap 1))
  rw [full,Nat.mul_add,← Nat.mul_assoc]
  exact Nat.le_of_lt (big _ (by omega))

def shiftList (moves : List Int) : List (Fin 1 × Int) := moves.map (fun δ => (0,δ))

theorem shifted_release (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D)
    (hh : 9 ≤ h) (offsets : Offsets r D h moves)
    (safe : SafeAt (r.b-1) (fun _ : Fin 1 => fun v => ¬ GoodStart r D U v) (shiftList moves) h)
    (size : ∀ δ ∈ moves, U*(translated (r.b-1) δ h+1) ≤ r.b^(h-1)) : Release r D h := by
  intro i hi pass j q T hj top first last inside early X run low high
  obtain ⟨δ,mem,pos,eq⟩ := offsets i hi pass j q T hj top first last inside early X run low high
  have valid := safe (0,δ) (List.mem_map.mpr ⟨δ,mem,rfl⟩) (by
    change 0 ≤ ↑((r.b-1)*h : Nat)+δ
    rwa [← eq])
  have actual : X (cut r.b h q) = (translated (r.b-1) δ h : Int) := by
    rw [translated,← eq,Int.toNat_of_nonneg pos]
  have start : T ≤ cut r.b h q := by unfold cut; have := inside.2; omega
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  exact release_of_start hr cov hh hg top first early start run actual
    (Classical.byContradiction valid) (size _ mem)

end Classification.General.Physical.Pre

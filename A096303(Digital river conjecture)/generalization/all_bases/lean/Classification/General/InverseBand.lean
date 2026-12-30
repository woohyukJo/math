import Classification.General.LineInterior
import Classification.General.ClockApprox

/-!
From approximate inverse times on one finite mesh to a bound for the
whole monotone record. Work in the second of b subcells so the two
bracketing levels can be chosen strictly inside the original interval.
-/

namespace Classification.General.LinePortion

open TerminatingLimit

/-- T and S are the time and position steps on the fine mesh. The last
passages are absolute clocks and need not lie in the original interval. -/
def InverseMesh (U Y T S N : Nat) (f : Nat → Nat) : Prop :=
  ∀ j, j ≤ N → ∃ t, dist t (U+j*T) ≤ T ∧ f t ≤ Y+j*S ∧ Y+j*S < f (t+1)

/-- The endpoints of the full mesh can in fact be omitted. -/
def InteriorMesh (U Y T S N : Nat) (f : Nat → Nat) : Prop :=
  ∀ j, 0 < j → j < N → ∃ t, dist t (U+j*T) ≤ T ∧ f t ≤ Y+j*S ∧ Y+j*S < f (t+1)

variable {b d h k U Y T S N L : Nat} {f : Nat → Nat}

theorem InverseMesh.interior (mesh : InverseMesh U Y T S N f) : InteriorMesh U Y T S N f :=
  fun j _ hj => mesh j (Nat.le_of_lt hj)

theorem InverseMesh.of_brackets {start width : Nat} {clock : Nat → Nat}
    (br : ∀ j, j ≤ N → ClockApprox.Bracket f start width (Y+j*S) (clock j))
    (near : ∀ j, j ≤ N → dist (start+clock j) (U+j*T) ≤ T) :
    InverseMesh U Y T S N f := by
  intro j hj
  have t := br j hj
  exact ⟨_, near j hj, t.below, by rw [Nat.add_assoc]; exact t.next⟩

/- At time U+L*T+t, let q be the preceding grid index. The last
passage of q-2 has ended, and that of q+2 has not yet ended. -/
private theorem squeeze (hT : 0 < T) (hL : 3 ≤ L) (hN : 3*L ≤ N)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v) (mesh : InteriorMesh U Y T S N f)
    (t : Nat) (ht : t ≤ L*T) :
    T*(Y+L*S) + S*t ≤ T*f (U+L*T+t) + T*(3*S) ∧
    T*f (U+L*T+t) ≤ T*(Y+L*S) + S*t + T*(3*S) := by
  let q := L + t/T
  have div : t/T ≤ L := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ _) ht) hT
  have left : q*T ≤ L*T+t := by
    unfold q
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
  have right : L*T+t < (q+1)*T := by
    unfold q
    rw [Nat.add_assoc, Nat.add_mul]
    exact Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)) _
  have hq : 3 ≤ q ∧ q+2 < N := by
    have lq : L ≤ q := Nat.le_add_right _ _
    have uq : q ≤ L+L := Nat.add_le_add_left div _
    omega
  have offset (x : Nat) : (q-2)*x + 2*x = q*x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
  obtain ⟨u, du, _, hu⟩ := mesh (q-2) (by omega) (by omega)
  obtain ⟨v, dv, hv, _⟩ := mesh (q+2) (by omega) hq.2
  have earlier : u+1 ≤ U+L*T+t := by
    have := offset T
    unfold dist at du
    omega
  have later : U+L*T+t ≤ v := by
    rw [Nat.add_mul] at dv
    rw [Nat.succ_mul] at right
    unfold dist at dv
    omega
  have lower : Y+(q+1)*S ≤ f (U+L*T+t) + 3*S := by
    have bound := Nat.lt_of_lt_of_le hu (mono earlier)
    have := offset S
    rw [Nat.succ_mul]
    omega
  have upper : f (U+L*T+t) ≤ Y + q*S + 3*S := by
    have bound := Nat.le_trans (mono later) hv
    rw [Nat.add_mul] at bound
    omega
  have matchWidth (a : Nat) : T * (a*S) = S * (a*T) := by ac_rfl
  have lhs := Nat.mul_le_mul_left T lower
  have rhs := Nat.mul_le_mul_left T upper
  rw [Nat.mul_add T Y, matchWidth, Nat.mul_add T (f _)] at lhs
  rw [Nat.mul_add T (Y+_), Nat.mul_add T Y, matchWidth] at rhs
  have hlo := Nat.mul_le_mul_left S left
  have hhi := Nat.mul_le_mul_left S (Nat.le_of_lt right)
  rw [Nat.mul_add] at hlo hhi
  rw [Nat.mul_add T Y, matchWidth]
  omega

/-- Conversion in integer units. T and S may be unrelated positive
widths, so the resulting slope need not be an integer. -/
theorem mesh_band (hT : 0 < T) (hL : 3 ≤ L) (hN : 3*L ≤ N)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v) (mesh : InteriorMesh U Y T S N f) :
    Band (U+L*T) (Y+L*S) (L*T) (L*S) (3*S) f := by
  constructor
  · intro t ht
    have h := Nat.mul_le_mul_left L (squeeze hT hL hN mono mesh t ht).1
    simpa only [Nat.mul_add, Nat.mul_assoc] using h
  · intro t ht
    have h := Nat.mul_le_mul_left L (squeeze hT hL hN mono mesh t ht).2
    simpa only [Nat.mul_add, Nat.mul_assoc] using h

theorem interior_inverse_band (hb : 3 ≤ b) (hd : 0 < d) (hh : d+1 ≤ h) (hk : d+1 ≤ k)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v)
    (mesh : InteriorMesh U Y (b^(h-(d+1))) (b^(k-(d+1))) (b^(d+1)) f) :
    Band (U+b^(h-1)) (Y+b^(k-1)) (b^(h-1)) (b^(k-1)) (3*b^(k-(d+1))) f := by
  have hp : 0 < b := by omega
  have hL : 3 ≤ b^d := by
    have := Nat.pow_le_pow_right hp (show 1 ≤ d from hd)
    rw [Nat.pow_one] at this
    omega
  have hN : 3*b^d ≤ b^(d+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hb
  have line := mesh_band (Nat.pow_pos hp) hL hN mono mesh
  rwa [← Nat.pow_add b d, ← Nat.pow_add b d,
       show d+(h-(d+1)) = h-1 by omega, show d+(k-(d+1)) = k-1 by omega] at line

/-- Squeeze the entire second subcell of an aligned pair of powers.
The margin d > 0 allows two neighboring mesh indices on either side. -/
theorem inverse_band (hb : 3 ≤ b) (hd : 0 < d) (hh : d+1 ≤ h) (hk : d+1 ≤ k)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v)
    (mesh : InverseMesh U Y (b^(h-(d+1))) (b^(k-(d+1))) (b^(d+1)) f) :
    Band (U+b^(h-1)) (Y+b^(k-1)) (b^(h-1)) (b^(k-1)) (3*b^(k-(d+1))) f :=
  interior_inverse_band hb hd hh hk mono mesh.interior

/-- The second subcell is still aligned, with one extra nonzero digit
in the starting position. -/
theorem second_prefix (hb : 2 ≤ b) (hh : 0 < h) (aligned : b^h ∣ U) :
    b^(h-1) ∣ U + b^(h-1) ∧ digits b (U + b^(h-1)) = digits b U + 1 := by
  have hd := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.sub_le h 1)) aligned
  refine ⟨Nat.dvd_add hd (Nat.dvd_refl _), ?_⟩
  obtain ⟨a, ha⟩ := aligned
  rw [Nat.mul_comm] at ha
  have lt := Nat.pow_lt_pow_of_lt hb (by omega : h-1 < h)
  have one : digits b (b^(h-1)) = 1 := by
    simpa [digits_small hb 1 hb] using digits_shift hb 1 (h-1)
  rw [ha, digits_prefix hb a h _ lt, digits_shift hb, one]

/-- On the two second subcells the digit increments cancel exactly. -/
theorem second_coefficient (hb : 2 ≤ b) (hh : 0 < h) (hk : 0 < k)
    (time : b^h ∣ U) (space : b^k ∣ Y) (A : Int) :
    Matched.coefficient b A (U + b^(h-1)) (Y + b^(k-1)) = Matched.coefficient b A U Y := by
  rw [Matched.coefficient, Matched.coefficient, (second_prefix hb hh time).2,
      (second_prefix hb hk space).2]
  omega

/-- Choose the mesh precision after specifying the desired relative error. -/
theorem inverse_band_scaled (hb : 3 ≤ b) (hd : 0 < d) (hh : d+1 ≤ h) (hk : d+1 ≤ k)
    (mono : ∀ {u v}, u ≤ v → f u ≤ f v)
    (mesh : InverseMesh U Y (b^(h-(d+1))) (b^(k-(d+1))) (b^(d+1)) f)
    {M : Nat} (prec : 3*M < b^d) :
    ∃ E : Nat, M*E < b^(k-1) ∧ Band (U+b^(h-1)) (Y+b^(k-1)) (b^(h-1)) (b^(k-1)) E f := by
  refine ⟨_, ?_, inverse_band hb hd hh hk mono mesh⟩
  have hmul := Nat.mul_lt_mul_of_pos_right prec (Nat.pow_pos (by omega) : 0 < b^(k-(d+1)))
  rw [← Nat.pow_add, show d+(k-(d+1)) = k-1 by omega, Nat.mul_comm 3, Nat.mul_assoc] at hmul
  exact hmul

private theorem eventual_mesh {R : Nat → Nat → Prop} (all : ∀ j ≤ N, Eventually (R j)) :
    Eventually fun n => ∀ j ≤ N, R j n := by
  induction N with
  | zero =>
    apply (all 0 (Nat.le_refl _)).imp
    intro n hn j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ N ih =>
    apply ((ih (fun j hj => all j (by omega))).and (all (N+1) (Nat.le_refl _))).imp
    intro n hn j hj
    rcases Nat.lt_or_eq_of_le hj with lt | eq
    · exact hn.1 j (by omega)
    · rw [eq]; exact hn.2

/-- Each level may have a different representation of its limiting clock,
and the brackets may use a moving origin. It suffices for the corresponding
exact grid points to agree eventually with the prescribed affine mesh. -/
theorem inverse_mesh_of_limits {depth origin width U Y T S : Nat → Nat}
    {y : Nat → Nat → Nat} (res : Nat)
    (precision : Eventually fun n => b^(depth n-res) ≤ T n)
    (levels : ∀ j ≤ N, ∃ (clock : Nat → Nat) (a p : Nat),
      Converges b depth clock a p ∧ Eventually fun n =>
        ClockApprox.Bracket (y n) (origin n) (width n) (Y n + j*S n) (clock n) ∧
        origin n + p*b^(depth n-a) = U n + j*T n) :
    Eventually fun n => InverseMesh (U n) (Y n) (T n) (S n) N (y n) := by
  apply eventual_mesh (R := fun j n => ∃ t, dist t (U n+j*T n) ≤ T n ∧
    y n t ≤ Y n+j*S n ∧ Y n+j*S n < y n (t+1))
  intro j hj
  obtain ⟨clock, a, p, lim, samples⟩ := levels j hj
  apply (precision.and ((lim res).and samples)).imp
  rintro n ⟨fine, close, br, aligned⟩
  refine ⟨origin n + clock n, ?_, br.below, by rw [Nat.add_assoc]; exact br.next⟩
  rw [← aligned]
  unfold dist at close ⊢
  omega

/-- A fixed subdivision may use its own eventual cutoff. By taking one
fine enough subdivision, the band holds at every subsequent sample with
the requested accuracy, uniformly at all integer times in the subcell. -/
theorem eventual_inverse_band (hb : 3 ≤ b) {h k U Y : Nat → Nat} {y : Nat → Nat → Nat}
    (time : Deep h) (space : Deep k) (mono : ∀ n, ∀ {u v}, u ≤ v → y n u ≤ y n v)
    (meshes : ∀ d : Nat, 0 < d → Eventually fun n =>
      InverseMesh (U n) (Y n) (b^(h n-(d+1))) (b^(k n-(d+1))) (b^(d+1)) (y n))
    (M : Nat) :
    Eventually fun n => ∃ E : Nat, M*E < b^(k n-1) ∧
      Band (U n+b^(h n-1)) (Y n+b^(k n-1)) (b^(h n-1)) (b^(k n-1)) E (y n) := by
  let d := 3*M+1
  have hd : 0 < d := Nat.succ_pos _
  have prec : 3*M < b^d := Nat.lt_trans (Nat.lt_succ_self _) (pow_grows (by omega) d)
  apply ((meshes d hd).and ((time (d+1)).and (space (d+1)))).imp
  rintro n ⟨mesh, hh, hk⟩
  exact inverse_band_scaled hb hd hh hk (mono n) mesh prec

end Classification.General.LinePortion

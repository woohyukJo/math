import Classification.General.OrderedPath
import Classification.General.OrderedMargin
import Classification.General.GridContinuity

/-!
OrderedCharge §§1–4. A bounded table of phase-dependent potentials and
the rational threshold imply the coefficient lower bound for every
exact aligned line of slope b in any group of the specified cycle.
-/

namespace Classification.General.OrderedCharge
open Mass LinePortion

variable {b n A K d k j q S x y e g lo hi : Nat} {c : Int} {z : Weight}
  {r : Obstruction.Row} {D : Data} {allow : Int → Prop} {f : Nat → Nat}

theorem partial_le (hb : 2 ≤ b) (hz : z.Valid) (A : Nat) (hq : q ≤ b^n) :
    sumLevels (rowWeight z b A n) q ≤ cumulative z b n q := by
  rw [← levelMass_cumulative hb hz hq]
  apply sumLevels_le
  intro i hi
  have inside := Nat.lt_of_lt_of_le hi hq
  rw [rowWeight, if_pos inside]
  exact adjusted_le hb hz inside A

theorem partial_tail (hb : 2 ≤ b) (hz : z.Valid) (A : Nat) (hq : q ≤ b^n) :
    kept z b A n ≤ sumLevels (rowWeight z b A n) q + ((geom z b)^n - cumulative z b n q) := by
  have total : sumLevels (rowWeight z b A n) q + sumLevels (missing z b A n) q =
      cumulative z b n q := by
    rw [← sumLevels_plus, ← levelMass_cumulative hb hz hq]
    apply sumLevels_congr
    intro i hi
    have inside := Nat.lt_of_lt_of_le hi hq
    rw [rowWeight, if_pos inside, missing, Nat.add_sub_of_le (adjusted_le hb hz inside A)]
  have partition := mass_partition hb hz A n
  have low : sumLevels (missing z b A n) q ≤ loss z b A n := sumLevels_mono _ hq
  omega

theorem Certificate.start (cert : Certificate r.b (cycle r) D) (hr : r ∈ Obstruction.rows)
    (fit : x/r.b + D.M ≤ r.b^n) :
    potential r D n e lo x ≤ D.S*cumulative (weight r.b) r.b n (x/r.b+D.M) := by
  have hb := cert.base
  have shift := cert.bound _ (phase_member hr e lo) _ (Nat.mod_lt x (by omega : 0 < r.b))
  have le : D.atRow (x/r.b) (phaseAt r e lo) (x%r.b) ≤ (x/r.b+D.M)*D.S := by
    rw [Data.atRow, Nat.add_mul]
    exact Nat.add_le_add_left shift _
  apply Nat.le_trans (integral_mono _ _ _ _ _ le)
  rw [integral_full cert.units]
  exact Nat.mul_le_mul_left _ (partial_le (by omega) cert.valid _ fit)

theorem Certificate.finish (cert : Certificate r.b (cycle r) D) (fit : y/r.b ≤ r.b^n) :
    let z := weight r.b
    D.S*kept z r.b D.A n ≤
      potential r D n e hi y + D.S*((geom z r.b)^n - cumulative z r.b n (y/r.b)) := by
  have hb := cert.base
  have bound := Nat.mul_le_mul_left D.S (partial_tail (by omega) cert.valid D.A fit)
  rw [Nat.mul_add, ← integral_full cert.units] at bound
  exact Nat.le_trans bound (Nat.add_le_add_right (integral_mono _ _ _ _ _ (Nat.le_add_right _ _)) _)

private theorem endpoints {B N F L R U V : Nat}
    (pos : 0 < S) (first : U ≤ S*L) (last : S*F ≤ V+S*R)
    (move : B*V ≤ B*U + N*S) : B*F ≤ N+B*(L+R) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = B*(S*F) := by ac_rfl
    _ ≤ B*(V+S*R) := Nat.mul_le_mul_left _ last
    _ = B*V + B*(S*R) := Nat.mul_add _ _ _
    _ ≤ B*(S*L) + N*S + B*(S*R) := Nat.add_le_add_right (Nat.le_trans move
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ first) _)) _
    _ = _ := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

theorem Certificate.window (cert : Certificate r.b (cycle r) D) (hr : r ∈ Obstruction.rows)
    (cheap : c+j ≤ (D.p : Int)) (span : lo ≤ hi) (clock : hi ≤ r.b^n)
    (path : ExactPortion r.b c lo hi f) (labels : Projection.Phases r.b c (Matched.Group r g) lo hi f)
    (inside : ∀ t, lo ≤ t → t < hi → f t < r.b^(n+1))
    (fit : f lo/r.b+D.M ≤ r.b^n) (stop : f hi/r.b ≤ r.b^n) :
    let z := weight r.b
    r.b^j * kept z r.b D.A n ≤
      (r.b-1)^j * (geom z r.b)^n +
      r.b^j * (cumulative z r.b n (f lo/r.b+D.M) +
        ((geom z r.b)^n - cumulative z r.b n (f hi/r.b))) := by
  obtain ⟨_, ⟨e, _, rfl⟩, phase⟩ := labels
  have move := cert.portion hr cheap span clock path phase inside
  dsimp only at move
  rw [Nat.mul_right_comm _ D.S] at move
  exact endpoints cert.units (cert.start (e := e) (lo := lo) hr fit)
    (cert.finish (e := e) (hi := hi) stop) move

private theorem endpoint_rows (hb : 11 ≤ b) (hm : D.M ≤ 9) (prec : k = d+2)
    (path : Witness b n (n+1) k c allow f) :
    f (b^(n-k))/b + D.M ≤ b^(n-d) ∧ f (b^n-b^(n-k))/b ≤ b^n ∧
    b^n-f (b^n-b^(n-k))/b ≤ b^(n-d) := by
  have hp : 0 < b := by omega
  obtain ⟨start, finish⟩ := path.endpoints (by omega)
  have span := path.inside
  have kn := path.time
  have endSize := (path.inputs (b^n-b^(n-k)) (by omega) (by omega)).2
  have fit : f (b^n-b^(n-k))/b < b^n := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rwa [← Nat.pow_succ]
  have eq : b^(n+1-k) = b^(n-k)*b := by rw [← Nat.pow_succ, show (n-k).succ = n+1-k by omega]
  rw [eq, ← Nat.mul_assoc] at start finish
  have left : f (b^(n-k))/b ≤ 4*b^(n-k) :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) start) hp
  have right : b^n - 4*b^(n-k) ≤ f (b^n-b^(n-k))/b := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.sub_mul, ← Nat.pow_succ]
    exact Nat.sub_le_iff_le_add.mpr finish
  have wide : 13*b^(n-k) ≤ b^(n-d) := by
    have big := Nat.mul_le_mul hb hb
    rw [show n-d = 2+(n-k) by omega, Nat.pow_add, Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < b^(n-k) := Nat.pow_pos hp
  omega

private theorem impossible {U B N L R T F : Nat} (pos : 0 < T)
    (start : (2*(U*B)+1)*L ≤ T) (finish : (2*(U*B)+1)*R ≤ T)
    (move : B*F ≤ N*T+B*(L+R)) (gap : U*N*T+T ≤ U*B*F) : False := by
  have up := Nat.mul_le_mul_left U move
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc U N, ← Nat.mul_assoc U B] at up
  have both := Nat.add_le_add start finish
  rw [← Nat.mul_add, Nat.succ_mul, Nat.mul_assoc 2] at both
  by_cases zero : L+R = 0
  · rw [zero, Nat.mul_zero] at up
    omega
  omega

/-- OrderedCharge (3) for the signed coefficient of an exact line of
    speed b. The temporal mesh is chosen after the price and its strict
    margin have been fixed. The proof works on every group of the cycle. -/
theorem Certificate.coefficient (cert : Certificate r.b (cycle r) D)
    (hr : r ∈ Obstruction.rows) (bound : Threshold r.b D.A j)
    (line : Realizes r.b c 1 (Matched.Group r g)) : (D.p : Int)-j+1 ≤ c := by
  apply Int.le_of_not_gt
  intro bad
  have cheap : c+j ≤ (D.p : Int) := by omega
  let z := weight r.b
  let U := reserve r.b
  let M := 2*(U*r.b^j)+1
  have hb := cert.base
  have hb2 : 2 ≤ r.b := by omega
  have bp : 0 < r.b := by omega
  have hz : z.Valid := cert.valid
  obtain ⟨d, modulus⟩ := GridContinuity.forward hb2 hz M
  let k := d+2
  have hk : 2 < r.b^k := by
    have big := Nat.pow_le_pow_right bp (by unfold k; omega : 1 ≤ k)
    rw [Nat.pow_one] at big
    omega
  obtain ⟨n, m, f, _, _, speed, path⟩ := line k hk k
  have eq : m = n+1 := by omega
  subst m
  let lo := r.b^(n-k)
  let hi := r.b^n-lo
  have cuts := path.inside
  have kn := path.time
  have dn : d ≤ n := by unfold k at kn; omega
  obtain ⟨left, stop, right⟩ := endpoint_rows hb cert.shifts.2 (d := d) rfl path
  have fit : f lo/r.b+D.M ≤ r.b^n :=
    Nat.le_trans left (Nat.pow_le_pow_right bp (Nat.sub_le _ _))
  have start := modulus n dn 0 _ (Nat.zero_le _) fit (by rw [Nat.sub_zero]; exact left)
  rw [cumulative_zero, Nat.sub_zero] at start
  have finish := modulus n dn _ _ stop (Nat.le_refl _) right
  rw [cumulative_top z bp] at finish
  have move := cert.window hr cheap (by unfold lo hi; omega : lo ≤ hi)
    (by unfold hi; omega : hi ≤ r.b^n) path.exactSteps path.labels
    (fun t ht ht' => (path.inputs t ht (by unfold hi lo at *; omega)).2) fit stop
  have split := cert.split
  have shifts := cert.shifts.1
  have pos : 0 < D.A := by unfold Data.A; split at split <;> omega
  have gap := retained_mass hb pos bound n
  exact impossible (Nat.pow_pos (geom_pos hz bp)) start finish move gap

end Classification.General.OrderedCharge

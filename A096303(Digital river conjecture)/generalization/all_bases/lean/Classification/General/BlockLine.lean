import Classification.General.BlockWindow

/-!
A finite forward graph excludes every line of slope b at coefficients
through a whenever the rational graph price has strict margin. Neither
the orders of the line witnesses nor the clock exponents are bounded.
-/
namespace Classification.General.Block

open Mass LinePortion
open OrderedCharge (weight)

variable {r : Obstruction.Row} {D : Data} {g n t a b j d k p : Nat}
  {c : Int} {f : Nat → Nat} {allow : Int → Prop}

/-- Trim one more digit than required by the modulus of continuity.
Round the initial block up and the terminal block down. -/
theorem witness_blocks (hb : 11 ≤ b) (large : k ≤ n) (eq : k=d+1) (order : j=n+D.k)
    (path : Witness b p j k c allow f) :
    row b D (f (b^(p-k)))+1 ≤ b^(n-d) ∧
    b^n - row b D (f (b^p-b^(p-k))) ≤ b^(n-d) := by
  have hb2 : 2 ≤ b := by omega
  have pos := size_pos D hb2
  obtain ⟨first,last⟩ := path.endpoints hb2
  have scale : b^(j-k) = b^(n-k)*D.size b := by
    rw [Data.size,← Nat.pow_add, show n-k+D.k=j-k by omega]
  rw [scale,← Nat.mul_assoc] at first last
  have low : row b D (f (b^(p-k))) ≤ 4*b^(n-k) :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.div_mul_le_self _ (D.size b)) first) pos
  have high : b^n - 4*b^(n-k) ≤ row b D (f (b^p-b^(p-k))) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.sub_mul,Data.size,← Nat.pow_add,← order]
    exact Nat.sub_le_iff_le_add.mpr last
  have wide : 5*b^(n-k) ≤ b^(n-d) := by
    rw [show n-d=(n-k)+1 by omega,Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have nonzero := Nat.pow_pos (by omega : 0 < b) (n:=n-k)
  omega

theorem Graph.coefficient (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (margin : Margin r.b D a)
    (line : Realizes r.b c 1 (Matched.Group r g)) : (a : Int)+1 ≤ c := by
  apply Int.le_of_not_gt
  intro bad
  have hb := G.base
  have h2 : 2 ≤ r.b := by omega
  have hp : 0 < r.b := by omega
  have hz := G.valid
  let z := weight r.b
  let M := 2*(factor r.b * rateCost r.b D a)+1
  obtain ⟨d,modulus⟩ := GridContinuity.forward h2 hz M
  let k := d+1
  have hk : 2 < r.b^k := by
    have := Nat.pow_le_pow_right hp (by unfold k; omega : 1 ≤ k)
    rw [Nat.pow_one] at this
    omega
  obtain ⟨p,j,f,_,large,speed,path⟩ := line k hk (k+D.k)
  let n := j-D.k
  have kk := G.order
  have wide : j=n+D.k := by unfold n; omega
  have broad : p=n+(D.k-1) := by omega
  have kn : k ≤ n := by omega
  have dn : d ≤ n := by unfold k at kn; omega
  let lo := r.b^(p-k)
  let hi := r.b^p-lo
  have inner := path.inside
  have span : lo ≤ hi := by unfold hi lo; omega
  have clock : hi ≤ r.b^(n+(D.k-1)) := by rw [← broad]; exact Nat.sub_le _ _
  have inRange (i : Nat) (low : lo ≤ i) (top : i ≤ hi) : f i < r.b^(n+D.k) := by
    rw [← wide]
    exact (path.inputs i low (by unfold hi lo at *; omega)).2
  obtain ⟨left,right⟩ := witness_blocks hb kn (by rfl : k = d+1) wide path
  have fit := row_lt (D:=D) (n:=n) h2 (inRange hi span (Nat.le_refl _))
  have le : row r.b D (f lo)+1 ≤ r.b^n :=
    Nat.le_trans left (Nat.pow_le_pow_right hp (Nat.sub_le _ _))
  have start := modulus n dn 0 _ (Nat.zero_le _) le (by rw [Nat.sub_zero]; exact left)
  rw [cumulative_zero,Nat.sub_zero] at start
  have finish := modulus n dn _ _ (Nat.le_of_lt fit) (Nat.le_refl _) right
  rw [cumulative_top z hp] at finish
  have lower := mass_bound h2 hz (Nat.le_of_lt (CellPrice.geom_gap h2 hz)) n
  have upper := G.window (a:=a) hr big (by omega) span clock path.exactSteps path.labels inRange
  exact gap_conflict (Nat.pow_pos (geom_pos hz hp)) margin start finish lower upper

end Classification.General.Block

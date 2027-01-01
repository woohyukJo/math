import Classification.General.PreZeroWindow

/-!
The initial phase condition can be dropped if D=b-1 extra ordinary
inputs are present. Multiplication by a power of two is injective
on the image of multiplication by 2^D modulo D. This lets us recover
the phase on the shorter suffix from just the last input residue.
-/
namespace Classification.General.PreTail

variable {D b d m n a t i L p h : Nat} {x : Nat → Int} {r : Obstruction.Row}

theorem cancel_stable (pos : 0 < D) (deep : D ≤ d)
    (same : 2^n*(2^d*m)%D = 2^n*(2^d*i)%D) :
    2^d*m%D = 2^d*i%D := by
  induction D using Nat.strongRecOn generalizing d with
  | ind D ih =>
    by_cases odd : D%2 = 1
    · exact odd_pow_two_cancel odd same
    have eq : D = 2*(D/2) := by omega
    have drop (z : Nat) : 2^d*z = 2*(2^(d-1)*z) := by
      rw [← Nat.mul_assoc,← Nat.pow_succ',show (d-1).succ = d by omega]
    have rearrange (z : Nat) :
        2^n*(2^d*z)%D = 2*(2^n*(2^(d-1)*z)%(D/2)) := by
      rw [drop z,Nat.mul_left_comm (2^n) 2]
      exact (congrArg (fun k => 2*(2^n*(2^(d-1)*z))%k) eq).trans
        (Nat.mul_mod_mul_left _ _ _)
    rw [rearrange m,rearrange i] at same
    have matchLow := ih (D/2) (by omega) (by omega) (by omega : D/2 ≤ d-1) (by omega)
    rw [drop m,drop i,eq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,matchLow]

theorem ordinary_step (hb : 2 ≤ b) (positive : 0 ≤ x t)
    (step : x (t+1) = Chart.positive b a t (x t).toNat) :
    residue b a (t+1) (x (t+1)) = (2*residue b a t (x t))%↑(b-1) := by
  unfold residue
  rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have delta := Int.dvd_sub (ExitEval.digit_dvd hb (x t).toNat) (ExitEval.digit_dvd hb t)
  simp only [Chart.phase]
  unfold Chart.positive at step
  rw [show x (t+1)-↑(t+1 : Nat)+a-1-2*(x t-↑t+a-1) =
    ((digits b (x t).toNat : Int)-↑(x t).toNat) - ((digits b t : Int)-t) by omega]
  exact Int.emod_eq_zero_of_dvd delta

theorem advance (hb : 2 ≤ b) (init : residue b a t (x t) = ↑(m%(b-1) : Nat))
    (ordinary : ∀ j, t ≤ j → j < t+n →
      0 ≤ x j ∧ x (j+1) = Chart.positive b a j (x j).toNat) :
    residue b a (t+n) (x (t+n)) = ↑(2^n*m%(b-1) : Nat) := by
  induction n with
  | zero => rwa [Nat.add_zero,Nat.pow_zero,Nat.one_mul]
  | succ n ih =>
    obtain ⟨positive,step⟩ := ordinary (t+n) (by omega) (by omega)
    have prev := ih (fun j l u => ordinary j l (by omega))
    rw [show t+(n+1)=t+n+1 by omega,ordinary_step hb positive step,prev,
      ← Int.ofNat_two,← Int.ofNat_mul,← Int.ofNat_emod,Nat.mul_mod_mod,
      ← Nat.mul_assoc,← Nat.pow_succ']

/-- Start with an arbitrary residue and a path ending in the
specified cycle. The first D ordinary steps erase the transient. -/
theorem stable_after (hr : r ∈ Obstruction.rows)
    (ordinary : ∀ j, t ≤ j → j < t+(r.b-1)+L →
      0 ≤ x j ∧ x (j+1) = Chart.positive r.b a j (x j).toNat)
    (last : residue r.b a (t+(r.b-1)+L) (x (t+(r.b-1)+L)) = ↑(phase r p 0)) :
    ∃ i, residue r.b a (t+(r.b-1)) (x (t+(r.b-1))) = ↑(2^i*r.x%(r.b-1) : Nat) := by
  have base := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have pos : (0:Int) < ↑(r.b-1 : Nat) := by omega
  let m := (residue r.b a t (x t)).toNat
  have init : residue r.b a t (x t) = ↑(m%(r.b-1) : Nat) := by
    have nonneg : 0 ≤ residue r.b a t (x t) := Int.emod_nonneg _ (by omega)
    unfold m
    rw [Int.ofNat_emod,Int.toNat_of_nonneg nonneg,residue,Int.emod_emod]
  let s := (r.b-1)+L
  have endpt := advance hb init (n:=s) (fun j l u => ordinary j l (by unfold s at u; omega))
  rw [show t+s=t+(r.b-1)+L by unfold s; omega,last,phase_zero hr] at endpt
  have period := Obstruction.row_period hr
  let u := p+r.ell*s-s
  have large := Nat.le_mul_of_pos_left s period.pos
  have same : 2^L*(2^(r.b-1)*m)%(r.b-1) =
      2^L*(2^(r.b-1)*(2^u*r.x))%(r.b-1) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc (2^L),← Nat.pow_add,
      show L+(r.b-1)=s by unfold s; omega,← Nat.mul_assoc (2^s),← Nat.pow_add,
      show s+u=p+r.ell*s by unfold u; omega,return_add period.hit]
    exact Int.ofNat_inj.mp endpt.symm
  have stable := cancel_stable (by omega) (Nat.le_refl _) same
  refine ⟨r.b-1+u,?_⟩
  rw [advance hb init (n:=r.b-1) (fun j l u => ordinary j l (by omega)),stable,
    Nat.pow_add,Nat.mul_assoc]

end Classification.General.PreTail

import Classification.General.CenterInternal

/-! Complementing both sides below a common center cancels every
high digit. The three-digit deficit recurrence then reaches the
center strictly before its clock, even at the final target. -/
namespace Classification.General.Center

variable {J : Job} {b P u i Z k t n : Nat} {x : Nat → Int} {r d v w : Int}

def debt (Z : Nat) (y : Int) : Int := (Z:Int)-1-y

theorem floor_align (b : Nat) (r w : Int) :
    floorAt b r w % ↑(b-1 : Nat) = r % ↑(b-1 : Nat) := by
  rw [floorAt,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show w-(w-r)%↑(b-1 : Nat)-r = w-r-(w-r)%↑(b-1 : Nat) by omega,
    Int.sub_emod,Int.emod_emod,Int.sub_self,Int.zero_emod]

theorem select_debt (hb : 2 ≤ b) (low : d ≤ w) (eq : d%↑(b-1 : Nat) = r%↑(b-1 : Nat)) :
    d ≤ floorAt b r w ∧ d%↑(b-1 : Nat) = floorAt b r w % ↑(b-1 : Nat) := by
  have same := eq.trans (floor_align b r w).symm
  have bound := Int.emod_lt_of_pos (w-r) (by omega : (0:Int) < ↑(b-1 : Nat))
  refine ⟨?_,same⟩
  apply Int.le_of_not_gt
  intro fail
  have := gap fail same
  unfold floorAt at *
  omega

theorem value_congr (hb : 2 ≤ b) (lo : 0 ≤ d) (hi : 0 ≤ v)
    (eq : d%↑(b-1 : Nat)=v%↑(b-1 : Nat)) (a : Int) (n : Nat) :
    (value b d-a-digits b n)%↑(b-1 : Nat) = (value b v-a-digits b n)%↑(b-1 : Nat) := by
  have same : value b d%↑(b-1 : Nat)=value b v%↑(b-1 : Nat) := by
    rw [value_mod hb lo,value_mod hb hi,Int.add_emod,Int.add_emod v,eq]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at same ⊢
  rwa [show value b d-a-digits b n - (value b v-a-digits b n) = value b d - value b v by omega]

theorem terminal_start (test : terminal b d n v = true) : 0 < n ∧ 0 ≤ v ∧ v < Q b := by
  cases n with
  | zero => rw [terminal] at test; contradiction
  | succ n =>
    rw [terminal] at test
    split at test
    · exact ⟨Nat.succ_pos _,by assumption⟩
    contradiction

theorem complement_step (hb : 2 ≤ b) (aligned : Q b ∣ Z)
    (clock : t+(n+1)=Z) (near : n < Q b) (pos : 0 ≤ x t)
    (low : 0 ≤ debt Z (x t)) (small : debt Z (x t) < Q b)
    (step : x (t+1)=Chart.positive b d t (x t).toNat) :
    debt Z (x (t+1)) = value b (debt Z (x t))-d-digits b n := by
  obtain ⟨q,eq⟩ := aligned
  rw [Nat.mul_comm] at eq
  have hq : 0 < q := by
    by_cases zero : q=0
    · rw [zero,Nat.zero_mul] at eq; omega
    omega
  have i := digits_before_boundary hb hq 3 n near
  have y := digits_before_boundary hb hq 3 (debt Z (x t)).toNat
    (by change _ < Q b; omega)
  change Z=q*b^3 at eq
  rw [← eq,show Z-1-n=t by omega] at i
  rw [← eq,show Z-1-(debt Z (x t)).toNat=(x t).toNat by unfold debt at *; omega] at y
  unfold Chart.positive at step
  unfold value debt at *
  omega

variable (path : Path J P u i x)
include path

theorem Path.reach (pt : Point J P u i x t) (aligned : Q J.b ∣ Z) (cap : Z ≤ P)
    (clock : t+n=Z) (near : n ≤ Q J.b)
    (test : terminal J.b J.a n v = true)
    (initial : debt Z (x t) ≤ v)
    (same : debt Z (x t)%↑(J.b-1) = v%↑(J.b-1)) :
    ∃ j, t ≤ j ∧ j < Z ∧ Point J P u i x j ∧ (Z:Int) ≤ x j := by
  have hb := path.base
  have base : 2 ≤ J.b := by omega
  induction n generalizing t v with
  | zero => have := terminal_start test; omega
  | succ n ih =>
    obtain ⟨_,lo,top⟩ := terminal_start test
    by_cases above : (Z:Int) ≤ x t
    · exact ⟨t,Nat.le_refl _,by omega,pt,above⟩
    have nonneg : 0 ≤ debt Z (x t) := by unfold debt; omega
    have bound := value_mono base nonneg initial top same.symm
    have eq := value_congr base nonneg lo same J.a n
    have step := complement_step base aligned clock near pt.positive nonneg
      (by omega) (path.step t pt.started (by omega) pt.positive)
    have size := Nat.le_of_dvd (by omega : 0 < Z) aligned
    have less : debt Z (x (t+1)) ≤ value J.b v-J.a-digits J.b n := by omega
    rw [terminal,if_pos (And.intro lo top)] at test
    simp only [sum3_eq base (by omega : v.toNat < Q J.b),sum3_eq base near,
      show v+↑(digits J.b v.toNat) = value J.b v from rfl] at test
    split at test
    · rename_i neg
      have hit : ↑Z ≤ x (t+1) := by unfold debt at less; omega
      have := of_decide_eq_true test
      exact ⟨t+1,by omega,by omega,path.one pt (by omega) (by omega),hit⟩
    have limit := (terminal_start test).2.2
    have next : 0 ≤ x (t+1) := by unfold debt at less; omega
    obtain ⟨j,a,b,c,d⟩ := ih (path.one pt next (by omega)) (by omega)
      (by omega) test less (by rw [step,eq])
    exact ⟨j,by omega,b,c,d⟩

theorem Path.reach_center (pt : Point J P u i x t) (align : Q J.b ∣ Z)
    (cap : Z ≤ P) (clock : t+U J.b=Z)
    (initial : -↑(U J.b)+J.offset (J.index i Z) ≤ x t-Z) :
    ∃ j, t ≤ j ∧ j < Z ∧ Point J P u i x j ∧ (Z:Int) ≤ x j := by
  have hb := path.base
  have split := splitQ J.b
  have mod := path.aligned Z pt.normal
  rw [show (↑t-(↑Z : Int)) = -↑(U J.b) by omega] at mod
  have eq : debt Z (x t)%↑(J.b-1) =
      (-1-J.res (J.index i Z) (-↑(U J.b)))%↑(J.b-1) := by
    rw [debt,show (↑Z-1-x t) = -1-(x t-↑Z) by omega,← mod,
      Int.sub_emod,Int.sub_emod (-1) ((x t-↑Z)%_),Int.emod_emod]
  have l : debt Z (x t) ≤ (U J.b:Int)-J.offset (J.index i Z)-1 := by unfold debt; omega
  have spec := select_debt (by omega : 2 ≤ J.b) l eq
  exact path.reach pt align cap clock (by omega) (path.at_center path.group align).terminal
    spec.1 spec.2

end Classification.General.Center

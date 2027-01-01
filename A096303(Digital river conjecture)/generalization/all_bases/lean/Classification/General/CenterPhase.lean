import Classification.General.CenterTable
import Classification.General.ExitApply
import Classification.General.RecoverLaw
import Classification.General.WaitLevel

/-! Selection of a tested phase at an aligned center. The label of an
exact path is always normalized at clock zero. -/
namespace Classification.General.Center

def Job.groups (J : Job) := Nat.gcd J.ell (Q J.b)

def Job.row (J : Job) : Obstruction.Row := ⟨J.b,J.x,J.ell,0,⟨[],[]⟩⟩

def Job.label (J : Job) (i : Nat) := (↑(2^i*J.x : Nat) : Int)

def Job.index (J : Job) (i Z : Nat) := (i+Z)%J.ell

structure Data (J : Job) : Prop where
  base : 11 ≤ J.b
  price : -↑J.b ≤ J.a
  period : 0 < J.ell
  cycle : 2^J.ell*J.x%(J.b-1) = J.x%(J.b-1)
  checked : test J = true
  recover : Recover.Law J.row J.a (Q J.b) J.b 16

structure PhaseCheck (J : Job) (p : Nat) : Prop where
  offset : -↑(U J.b) < J.offset p ∧ J.offset p < ↑(V J.b)
  terminal : Center.terminal J.b J.a (U J.b) (deficit J p) = true
  pass : ∀ k, 3 ≤ k → k ≤ 16 → check J p k = true

variable {J : Job} {i p Z t b : Nat} {x : Int}

theorem shifted_offset (J : Job) (i Z : Nat) :
    J.offset (J.index i Z+Q J.b) = J.offset (J.index i (Z+Q J.b)) := by
  rw [Job.offset,Job.index,Nat.mod_add_mod,Job.offset,Job.index,Nat.mod_mod,Nat.add_assoc]

theorem halves (hb : 11 ≤ b) : b < V b ∧ b < U b ∧ V b < Q b ∧ U b < Q b := by
  have := Q_big hb
  unfold V U
  unfold V
  omega

theorem Data.at_center (d : Data J) (group : i%J.groups=J.g) (div : Q J.b ∣ Z) :
    PhaseCheck J (J.index i Z) := by
  have lg : J.groups ∣ J.ell := Nat.gcd_dvd_left _ _
  have center : J.groups ∣ Z := Nat.dvd_trans (Nat.gcd_dvd_right _ _) div
  have eq : J.index i Z % J.groups = J.g := by
    rw [Job.index,Nat.mod_mod_of_dvd _ lg,← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd center,
      Nat.add_zero,group]
  have test := List.all_eq_true.mp d.checked (J.index i Z)
    (List.mem_range.mpr (Nat.mod_lt _ d.period))
  simp only [← show J.groups=Nat.gcd J.ell (Q J.b) from rfl,eq,if_true] at test
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨first,endpt⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨of_decide_eq_true first,endpt,?_⟩
  intro k low high
  have := List.all_eq_true.mp all (k-3) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel low] at this

theorem phase_time (J : Job) (i Z t : Nat) :
    ((↑(J.index i Z)+(↑t-(↑Z : Int)))%↑J.ell).toNat = (t+i)%J.ell := by
  apply Int.ofNat_inj.mp
  have eq : ((↑(J.index i Z)+(↑t-(↑Z : Int)))%↑J.ell) = ↑((t+i)%J.ell : Nat) := by
    rw [Job.index,Int.ofNat_emod, Int.ofNat_emod,Int.add_emod,Int.emod_emod,← Int.add_emod,
      show (↑(i+Z : Nat)+(↑t-(↑Z : Int))) = ↑(t+i : Nat) by omega]
  rw [eq,Int.toNat_ofNat]

theorem Data.aligned (d : Data J) (Z : Nat)
    (normal : Chart.Normal J.b J.a ⟨t,x⟩ (J.label i)) :
    (x-Z)%↑(J.b-1) = J.res (J.index i Z) (↑t-Z) := by
  have label : (↑(J.phase (J.index i Z) (↑t-Z)) : Int) =
      (x-↑t+J.a-1)%↑(J.b-1) := by
    rw [Job.phase,phase_time,return_mod d.cycle,Int.ofNat_emod,
       Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^t),Int.natCast_pow,Int.ofNat_two]
    exact normal.symm
  rw [Job.res,label]
  rw [show (x-↑t+J.a-1)%↑(J.b-1)+(↑t-↑Z : Int)-J.a+1 =
      (x-↑t+J.a-1)%↑(J.b-1)+(↑t-↑Z-J.a+1) by omega]
  rw [Int.add_emod,Int.emod_emod,← Int.add_emod]
  congr 1
  omega

end Classification.General.Center

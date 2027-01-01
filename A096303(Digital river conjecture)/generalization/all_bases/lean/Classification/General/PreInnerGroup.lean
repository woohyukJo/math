import Classification.General.PreInnerRates
import Classification.General.PreBackward
import Classification.General.PeakBatch
import Classification.General.OrderedBatch

/-!
For a realized line the phase may depend on the precision. Freeze one
stable residue on a cofinal sequence of witnesses, then lower the
precision to any prescribed value and apply the group estimates.
-/
namespace Classification.General.PreInner

open Projection LinePortion Matched
open OrderedCharge.Batch (Speeds)

variable {b y n p j k L : Nat} {c v u z : Int} {f : Nat → Nat}

theorem stable_dvd (st : StableNonzero b u) (hy : u % ↑(b-1 : Nat) = ↑y) :
    Nat.gcd (b-1) 256 ∣ y := by
  obtain ⟨q,pos,ret⟩ := st.2
  have period (a : Nat) : (↑(2^(q*a) : Nat)*u) % ↑(b-1 : Nat) = u % ↑(b-1 : Nat) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,Nat.pow_add,Int.ofNat_mul,Int.mul_assoc,Int.natCast_pow 2 q,
        Int.ofNat_two,Int.mul_emod _ ((2 : Int)^q*u),ret,← Int.mul_emod]
      exact ih
  have low := Nat.le_mul_of_pos_left 8 pos
  have multiple : Nat.gcd (b-1) 256 ∣ 2^(q*8) :=
    Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.pow_dvd_pow 2 low)
  have hd := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (b-1) 256)
  apply Int.ofNat_dvd.mp
  apply Int.dvd_of_emod_eq_zero
  rw [← hy,← period 8,Int.emod_emod_of_dvd _ hd]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.ofNat_dvd.mpr multiple) (Int.dvd_mul_right _ _))

theorem change_precision (hb : 2 ≤ b) (w : Witness b p j n c (StableNonzero b) f)
    (phase : PortionPhase b c (b^(p-n)) (b^p-b^(p-n)) f u)
    (agree : u % ↑(b-1 : Nat) = z % ↑(b-1 : Nat))
    {allow : Int → Prop} (ok : allow z) (hk : k ≤ n) (large : 2 < b^k) :
    Witness b p j k c allow f := by
  have ht := w.time
  have hs := w.position
  have kp : k ≤ p := by omega
  have kj : k ≤ j := by omega
  have size := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (by omega : 0 < b) (n := p-k))
  rw [Nat.two_mul,Nat.mul_comm (b^k),Nat.pow_sub_mul_pow b kp] at size
  have early := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : p-n ≤ p-k)
  have room := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : j-n ≤ j-k)
  have acc (t : Nat) (hl : b^(p-k) ≤ t) (hu : t+b^(p-k) ≤ b^p) :
      ((↑(b^p : Nat) : Int)*↑(f t) - ↑(b^j : Nat)*t).natAbs ≤ b^p*(3*b^(j-k)) :=
    Nat.le_trans (w.accuracy t (by omega) (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have label (t : Nat) (hl : b^(p-k) ≤ t) (hu : t ≤ b^p-b^(p-k)) :
      Chart.Normal b c ⟨t,↑(f t)⟩ z := by
    have e := phase t (by omega) (by omega)
    unfold Chart.Normal at e ⊢
    rw [e,Int.mul_emod _ u,agree,← Int.mul_emod]
  refine ⟨kp,kj,size,w.exactSteps.restrict early (by omega),⟨z,ok,label⟩,
    fun t hl hu => w.inputs t (by omega) (by omega),acc,?_⟩
  have space : b^j*b^(p-k) ≤ b^p*b^(j-k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show j+(p-k) = p+(j-k) by omega]
    exact Nat.le_refl _
  rw [show 4*b^(j-k) = 3*b^(j-k)+b^(j-k) by omega]
  exact local_band (Nat.le_of_lt size) space
    (fun t hl hu => Nat.le_of_lt (w.inputs t (by omega) (by omega)).2) acc

private def At (b n y : Nat) (c v : Int) : Prop :=
  Nat.gcd (b-1) 256 ∣ y ∧ ∃ (p j : Nat) (f : Nat → Nat) (u : Int),
    n ≤ p ∧ n ≤ j ∧ (j : Int)-p = v ∧ Witness b p j n c (StableNonzero b) f ∧
    u % ↑(b-1 : Nat) = ↑y ∧ PortionPhase b c (b^(p-n)) (b^p-b^(p-n)) f u

theorem realized_group (hb : 128 ≤ b) (upper : b ≤ 256)
    (line : Realizes b c v (StableNonzero b)) :
    ∃ r ∈ Obstruction.rows, r.b = b ∧ ∃ i < r.groups, Realizes r.b c v (Group r i) := by
  have often (N : Nat) : ∃ n ≥ N, ∃ y, 1 ≤ y ∧ y < b-1 ∧ At b n y c v := by
    let n := N+1
    have high := Nat.pow_le_pow_right (by omega : 0 < b) (by unfold n; omega : 1 ≤ n)
    rw [Nat.pow_one] at high
    obtain ⟨p,j,f,hp,hj,slope,path⟩ := line n (by omega) n
    obtain ⟨u,st,phase⟩ := path.labels
    let y := (u % ↑(b-1 : Nat)).toNat
    have nz := st.1
    have lo := Int.emod_nonneg u (by omega : (↑(b-1 : Nat) : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos u (by omega : (0 : Int) < ↑(b-1 : Nat))
    have val : u % ↑(b-1 : Nat) = ↑y := (Int.toNat_of_nonneg lo).symm
    exact ⟨n,by unfold n; omega,y,by omega,by omega,stable_dvd st val,
      p,j,f,u,hp,hj,slope,path,val,phase⟩
  obtain ⟨y,hy,hy',many⟩ := LinePrice.often_one (test := fun n y => At b n y c v) often
  obtain ⟨_,_,div,_⟩ := many 0
  obtain ⟨r,hr,base,k,_,key⟩ := Obstruction.rows_cover (by omega : 11 ≤ b) upper hy hy' div
  have g := (Obstruction.row_groups hr).1
  refine ⟨r,hr,base,k%r.groups,Nat.mod_lt _ g,?_⟩
  rw [base]
  intro L hL N
  obtain ⟨n,hn,_,p,j,f,u,hp,hj,slope,path,val,phase⟩ := many (L+N)
  have agree : u % ↑(b-1 : Nat) = (↑(2^k*r.x : Nat) : Int) % ↑(b-1 : Nat) := by
    rw [val,← Int.ofNat_emod,key]
  exact ⟨p,j,f,by omega,by omega,slope,change_precision (by omega) path phase agree
    (show Group r (k%r.groups) _ from ⟨k,rfl,rfl⟩) (by omega) hL⟩

theorem rates_of_records (hb : 128 ≤ b) (upper : b ≤ 256)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → r.b = b → PeakBatch.Peaks r D)
    (speeds : ∀ r D, (r,D) ∈ Requests.records → r.b = b → Speeds r D) : Rates b := by
  have mem (r : Obstruction.Row) (hr : r ∈ Obstruction.rows) :
      ∃ D, (r,D) ∈ Requests.records := by
    rw [← Requests.records_rows] at hr
    obtain ⟨⟨s,D⟩,hm,h⟩ := List.mem_map.mp hr
    change s = r at h
    subst s
    exact ⟨D,hm⟩
  constructor
  · intro c v _ line
    obtain ⟨r,hr,base,i,hi,localLine⟩ := realized_group hb upper line
    obtain ⟨D,has⟩ := mem r hr
    obtain ⟨K,peak⟩ := peaks r D has base i hi
    have cv := Requests.record_covered has
    have cf := cv.shape.2.2.2.2.2.1
    have floor := GroupTiming.min_le_floor cv hi
    have low := localLine.coefficient_lower (Nat.le_trans (by decide) (Obstruction.row_radix hr).1)
      (K := K) (linear_of_top hr peak)
    unfold slow
    omega
  intro c line
  obtain ⟨r,hr,base,i,hi,localLine⟩ := realized_group hb upper line
  obtain ⟨D,has⟩ := mem r hr
  have le := speeds r D has base i hi c localLine
  rw [Physical.Pre.local_speed has (by omega) hi] at le
  have := (Physical.Pre.room has (by omega)).1
  omega

end Classification.General.PreInner

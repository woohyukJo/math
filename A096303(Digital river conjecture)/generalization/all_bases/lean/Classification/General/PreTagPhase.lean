import Classification.General.PreTagStable
import Classification.General.PreTower

/-! The tag advances the actual residue by the remaining lead.
On a simple cut only the elapsed clocks determine the transition
between tags. No inverse of two modulo b-1 is used. -/
namespace Classification.General.PreTag
open PreTerminal Matched

def roll (b t : Nat) (p : Int) := ((2:Int)^t*p)%↑(b-1)
def raw (g : Int) (c : Mark) : Int := ↑c.gain-↑c.miss+↑c.lead+g-1
def stamp (b : Nat) (g : Int) (c : Mark) := roll b c.lead (raw g c)
def label (r : Obstruction.Row) (i : Nat) : Int := ↑(2^i*r.x%(r.b-1) : Nat)

variable {R₀ : Nat}
variable {b k L U N t s m n i T Y v lo hi : Nat} {g p q : Int} {allow : Int → Prop}
    {c y : Mark} {x : Nat → Nat} {r : Obstruction.Row}

private theorem two_add (m n : Nat) :
    (2:Int)^m * 2^n = 2^(m+n) := by
  rw [← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_pow,
    Nat.pow_add,Int.ofNat_mul]

theorem roll_congr (h : p%↑(b-1)=q%↑(b-1)) (m : Nat) :
    roll b m p = roll b m q := by
  rw [roll,roll,Int.mul_emod,h,← Int.mul_emod]

theorem roll_add (b m n : Nat) (p : Int) :
    roll b m (roll b n p) = roll b (m+n) p := by
  rw [roll,roll,roll,Int.mul_emod,Int.emod_emod,← Int.mul_emod,← Int.mul_assoc,two_add]

theorem roll_value (r : Obstruction.Row) (m i : Nat) :
    roll r.b m ↑(2^i*r.x : Nat) = label r (m+i) := by
  rw [roll,label,Int.ofNat_emod,Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^m),
    Int.natCast_pow,Int.ofNat_two]

theorem roll_label (r : Obstruction.Row) (m i : Nat) :
    roll r.b m (label r i) = label r (m+i) := by
  rw [← roll_value]
  apply roll_congr
  rw [label,Int.ofNat_emod,Int.emod_emod]

theorem tower_label (hr : Tower r R₀) (eq : m%r.ell=n%r.ell) :
    label r m=label r n := by
  have period := hr.period
  rw [label,label,← return_mod period.hit m,eq,return_mod period.hit]

theorem label_eq (hr : r ∈ Obstruction.rows) (eq : m%r.ell=n%r.ell) :
    label r m=label r n := tower_label (checked hr) eq

theorem raw_eq (hb : 2 ≤ b) (clock : t+c.lead=T) (state : v+c.miss=b*T+c.gain) (g : Int) :
    raw g c % ↑(b-1) = Chart.phase g ⟨t,v⟩ % ↑(b-1) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-(T:Int),?_⟩
  rw [Int.mul_neg,← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left T (by omega : 0 < b)
  simp only [raw,Chart.phase]
  omega

theorem atCut (hb : 2 ≤ b) (clock : t+c.lead=T) (state : v+c.miss=b*T+c.gain)
    (norm : Chart.Normal b g ⟨t,v⟩ p) : stamp b g c = roll b T p := by
  have start := (raw_eq hb clock state g).trans norm
  change raw g c % ↑(b-1) = ((2:Int)^t*p)%↑(b-1) at start
  rw [stamp,roll_congr start,roll,← Int.mul_assoc,two_add,Nat.add_comm c.lead,clock]
  rfl

theorem fromRecord (hb : 2 ≤ b) (present : Record b g allow L U k c) :
    ∃ p, allow p ∧ stamp b g c = roll b (b^k) p := by
  obtain ⟨_,lo,hi,x,p,_,_,ok,phase,a⟩ := present
  have state := a.value
  rw [Nat.pow_succ'] at state
  exact ⟨p,ok,atCut hb a.clock state (phase hi a.ord (Nat.le_refl _))⟩

theorem tower_orbit (hr : Tower r R₀) (hk : R₀ ≤ k)
    (present : Record r.b g (Group r i) L U k c) :
    ∃ j, j%r.groups=i ∧ stamp r.b g c=label r j := by
  have base := hr.large
  obtain ⟨_,⟨j,group,rfl⟩,eq⟩ := fromRecord (by omega : 2 ≤ r.b) present
  refine ⟨r.b^k+j,?_,eq.trans (roll_value r _ j)⟩
  rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (hr.divides hk),Nat.zero_add]
  exact group

theorem onOrbit (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k)
    (present : Record r.b g (Group r i) L U k c) :
    ∃ j, j%r.groups=i ∧ stamp r.b g c=label r j :=
  tower_orbit (checked hr) hk present

theorem advance (hb : 2 ≤ b) (path : ExactPortion b g lo hi x) (ord : lo ≤ hi) :
    Chart.phase g ⟨hi,x hi⟩ % ↑(b-1) =
      roll b (hi-lo) (Chart.phase g ⟨lo,x lo⟩) := by
  have digit (u : Nat) : ((b-1 : Nat) : Int) ∣ (digits b u : Int)-u := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,
      digits_mod hb]
  obtain ⟨j,rfl⟩ := Nat.le.dest ord
  clear ord
  rw [Nat.add_sub_cancel_left]
  induction j with
  | zero => simp only [Nat.add_zero,roll,Int.pow_zero,Int.one_mul]
  | succ j ih =>
    have prev := ih (path.restrict (Nat.le_refl _) (by omega))
    have step := path (lo+j) (by omega) (by omega)
    unfold Chart.positive at step
    have two : Chart.phase g ⟨lo+j+1,x (lo+j+1)⟩ % ↑(b-1) =
        roll b 1 (Chart.phase g ⟨lo+j,x (lo+j)⟩) := by
      rw [roll,show (2:Int)^1=2 by decide,Int.emod_eq_emod_iff_emod_sub_eq_zero]
      apply Int.emod_eq_zero_of_dvd
      rw [show Chart.phase g ⟨lo+j+1,x (lo+j+1)⟩-2*Chart.phase g ⟨lo+j,x (lo+j)⟩ =
        ((digits b (x (lo+j)):Int)-x (lo+j))-((digits b (lo+j):Int)-↑(lo+j : Nat)) by
        simp only [Chart.phase]; omega]
      exact Int.dvd_sub (digit _) (digit _)
    rw [show lo+j.succ=lo+j+1 by omega,two,show j+1=1+j by omega,← roll_add]
    apply roll_congr
    rw [prev,roll,Int.emod_emod]

theorem transport (hb : 2 ≤ b) (edge : Link b g k c y) :
    stamp b g y = roll b (b^k) (stamp b g c) := by
  obtain ⟨lo,hi,x,clock,state,path,a⟩ := edge
  have first : x lo+c.miss=b*((b-1)*b^k)+c.gain := by
    rw [state,Nat.pow_succ',Nat.mul_left_comm]
  have last : x hi+y.miss=b*(b*b^k)+y.gain := by
    rw [a.value,Nat.pow_succ']
  have start := raw_eq hb clock first g
  have final := (raw_eq hb a.clock last g).trans (advance hb path a.ord)
  have sum : y.lead+(hi-lo)=b^k+c.lead := by
    have := a.ord
    have := a.clock
    rw [Nat.sub_mul,Nat.one_mul] at clock
    have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < b)
    omega
  have endeq : raw g y%↑(b-1)=roll b (hi-lo) (raw g c) :=
    final.trans (roll_congr start.symm _)
  rw [stamp,stamp,roll_add,← sum,← roll_add]
  apply roll_congr
  rw [endeq,roll,Int.emod_emod]

end Classification.General.PreTag

import Classification.General.PreUnitRecordFreeze
import Classification.General.PreUnitRecordPresence

/-! The unit-scale mark has the same stamp as the fast-scale mark.
The removed position and time pivots now cancel exactly. -/
namespace Classification.General.PreUnitRecord
open PreTerminal Matched PreTag

variable {b k L U N t T v i : Nat} {a p : Int} {allow : Int → Prop}
  {c y : Mark} {r : Obstruction.Row} {P : Mark → Prop}

theorem raw_eq (clock : t+c.lead=T) (value : v+c.miss=T+c.gain) (a : Int) :
    raw a c = Chart.phase a ⟨t,v⟩ := by
  simp only [raw,Chart.phase]
  omega

theorem atCut (clock : t+c.lead=T) (value : v+c.miss=T+c.gain)
    (norm : Chart.Normal b a ⟨t,v⟩ p) : stamp b a c = roll b T p := by
  have eq : raw a c % ↑(b-1) = roll b t p % ↑(b-1) := by
    rw [raw_eq clock value,roll,Int.emod_emod]
    exact norm
  rw [stamp,roll_congr eq,roll_add,Nat.add_comm c.lead,clock]

theorem fromRecord (present : Record b a allow L U k c) :
    ∃ p, allow p ∧ stamp b a c = roll b (b^k) p := by
  obtain ⟨_,lo,hi,x,p,_,_,ok,tag,event⟩ := present
  exact ⟨p,ok,atCut event.clock event.value (tag hi event.ord (Nat.le_refl _))⟩

theorem onOrbit (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k)
    (present : Record r.b a (Group r i) L U k c) :
    ∃ j, j%r.groups=i ∧ stamp r.b a c=label r j := by
  obtain ⟨_,⟨j,group,rfl⟩,eq⟩ := fromRecord present
  refine ⟨r.b^k+j,?_,eq.trans (roll_value r _ j)⟩
  rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (Obstruction.groups_dvd_width hr hk),Nat.zero_add]
  exact group

theorem transport (hb : 2 ≤ b) (edge : Link b a k c y) :
    stamp b a y = roll b (b^k) (stamp b a c) := by
  obtain ⟨lo,hi,x,clock,state,path,event⟩ := edge
  have eq := advance hb path event.ord
  rw [← raw_eq event.clock event.value,← raw_eq clock state] at eq
  have sum : y.lead+(hi-lo)=b^k+c.lead := by
    have := event.ord
    have := event.clock
    rw [Nat.sub_mul,Nat.one_mul] at clock
    have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < b)
    omega
  rw [stamp,stamp,roll_add,← sum,← roll_add]
  apply roll_congr
  rw [eq,roll,Int.emod_emod]

theorem Permutes.iterate (turn : Permutes b a k P) (hb : 2 ≤ b) (present : P c) (n : Nat) :
    ∃ y, P y ∧ stamp b a y = roll b (n*b^k) (stamp b a c) := by
  induction n with
  | zero =>
    refine ⟨c,present,?_⟩
    rw [Nat.zero_mul,stamp,roll_add,Nat.zero_add]
  | succ n ih =>
    obtain ⟨x,px,eq⟩ := ih
    obtain ⟨z,pz,edge⟩ := turn.next x px
    exact ⟨z,pz,by rw [transport hb edge,eq,roll_add,Nat.succ_mul,Nat.add_comm (n*b^k)]⟩

theorem Fixed.allTags (h : Fixed r.b a (Group r i) L U N P)
    (hr : r ∈ Obstruction.rows) (some : ∃ c, P c) :
    ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c := by
  let k := N+8
  have deep : 8 ≤ k := by unfold k; omega
  have large : N ≤ k := Nat.le_add_right _ _
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨x,px⟩ := some
  obtain ⟨m,hm,tag⟩ := onOrbit hr deep ((h.same k large x).mp px)
  intro j hj
  obtain ⟨n,eq⟩ := reach hr deep (hm.trans hj.symm)
  obtain ⟨y,py,state⟩ := (h.turn k large).iterate (by omega) px n
  exact ⟨y,py,by rw [state,tag,roll_label,label_eq hr eq]⟩

end Classification.General.PreUnitRecord

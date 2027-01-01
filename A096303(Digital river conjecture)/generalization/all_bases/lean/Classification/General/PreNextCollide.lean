import Classification.General.PreNextCircuit
import Classification.General.PreTagCollision

/-! Apply the digit identities of PreTag to a circuit with stable
raw residues. The cut windows are the only input depending on
the representation of the records. -/
namespace Classification.General.PreNext
open PreTerminal (Mark)
open PreTag

structure Tagged (r : Obstruction.Row) (a N : Nat) (P : Mark → Prop) : Prop extends
    Circuit r.b a N P where
  rawLabel : ∀ {c}, P c → ∃ t, raw a c % ↑(r.b-1)=label r t

variable {b a k w E R U X f j N u v : Nat} {r : Obstruction.Row}
    {c y : Mark} {P : Mark → Prop} {x z : Nat → Nat}

namespace Tagged
variable (h : Tagged r a N P)
include h

theorem rawSame (hr : r ∈ Obstruction.rows) (pc : P c) (py : P y)
    (lead : c.lead=y.lead) (same : stamp r.b a c=stamp r.b a y) :
    raw a c%↑(r.b-1)=raw a y%↑(r.b-1) := by
  obtain ⟨m,l⟩ := h.rawLabel pc
  obtain ⟨n,u⟩ := h.rawLabel py
  rw [l,u]
  apply cancel_label (n:=y.lead) hr
  rw [stamp,stamp,lead,roll,roll,Int.mul_emod,l,Int.mul_emod _ (raw a y),u] at same
  rw [roll,roll,Int.mul_emod,Int.mul_emod _ (label r n),label,label,
    Int.ofNat_emod,Int.ofNat_emod,Int.emod_emod,Int.emod_emod]
  rw [label,label,Int.ofNat_emod,Int.ofNat_emod] at same
  exact same

theorem misses (hr : r ∈ Obstruction.rows) (pc : P c) (py : P y)
    (lc : c.miss=u+1) (ly : y.miss=v+1) (same : stamp r.b a c=stamp r.b a y) : c=y := by
  by_cases eq : c=y
  · exact eq
  have base := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have cl := h.kind pc
  have yl := h.kind py
  have congr := h.rawSame hr pc py (by omega) same
  have gap : u%(r.b-1)=v%(r.b-1) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at congr
    rw [show raw a c-raw a y=(v:Int)-u by unfold raw; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod] at congr
    exact Int.ofNat_inj.mp congr.symm
  have costs : (F r.b u+2)%(r.b-1)=(F r.b v+2)%(r.b-1) := by
    rw [← Nat.mod_add_mod,F_mod hb gap,Nat.mod_add_mod]
  obtain ⟨k,hk,s,t,left,right,ls,lt,hit⟩ :=
    equal_trial hb (r.b-1+a) (N+3+u+v) costs
  obtain ⟨x,f,w,z,sep⟩ := h.separate hb (by omega : N+3 ≤ k) pc py eq
  have := pow_grows hb (k+1)
  have split := sep.split w z (t:=T r.b k+1) (by omega) (by omega) (by omega)
  rw [w.missed hb (by omega) (by omega) lc (by omega) left,
    z.missed hb (by omega) (by omega) ly (by omega) right] at split
  exact False.elim (split_above hb ls lt split hit)

theorem hits (hr : r ∈ Obstruction.rows) (pc : P c) (py : P y)
    (lc : c.lead=j+1) (ly : y.lead=j+1) (same : stamp r.b a c=stamp r.b a y) : c=y := by
  by_cases eq : c=y
  · exact eq
  have base := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have cl := h.kind pc
  have yl := h.kind py
  have congr := h.rawSame hr pc py (by omega) same
  have gap : c.gain%(r.b-1)=y.gain%(r.b-1) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at congr
    rw [show raw a c-raw a y=(c.gain:Int)-y.gain by unfold raw; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod] at congr
    exact Int.ofNat_inj.mp congr
  have costs : (F r.b c.gain+(a+2+digits r.b j))%(r.b-1)=
      (F r.b y.gain+(a+2+digits r.b j))%(r.b-1) := by
    rw [← Nat.mod_add_mod,F_mod hb gap,Nat.mod_add_mod]
  obtain ⟨k,hk,s,t,left,right,ls,lt,hit⟩ :=
    equal_trial hb 0 (N+3+c.gain+y.gain) costs
  obtain ⟨x,f,w,z,sep⟩ := h.separate hb (by omega : N+3 ≤ k) pc py eq
  have := pow_grows hb (k+1)
  have split := sep.split w z (t:=T r.b k-j) (by omega) (by omega) (by omega)
  rw [w.early hb lc (by omega) (by omega) left,z.early hb ly (by omega) (by omega) right]
    at split
  exact False.elim (split_below hb ls lt split hit)

theorem equal (hr : r ∈ Obstruction.rows) (pc : P c) (py : P y)
    (nc : ¬ PreTag.Zero c) (ny : ¬ PreTag.Zero y) (lead : c.lead=y.lead)
    (same : stamp r.b a c=stamp r.b a y) : c=y := by
  unfold PreTag.Zero at nc ny
  by_cases eq : c.lead=0
  · exact h.misses (u:=c.miss-1) (v:=y.miss-1) hr pc py (by omega) (by omega) same
  exact h.hits (j:=c.lead-1) hr pc py (by omega) (by omega) same

end Tagged

private theorem congruence (hb : 2 ≤ b) (pack : PreTag.Packed b k w R U X)
    (left : Left b a w R U c f) (right : Right b a w R U y j)
    (one : Window b a k c x) (two : Window b a k y z)
    (same : stamp b a c=stamp b a y) : b-1 ∣ f+j := by
  have low := left pack one
  have high := right pack two
  have tag := one.phase hb (by decide : 2 ≤ 3)
  rw [same,← two.phase hb (by decide : 2 ≤ 3)] at tag
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp tag.symm
  rw [show Chart.phase a ⟨T b k+2,z (T b k+2)⟩-Chart.phase a ⟨T b k+2,x (T b k+2)⟩ =
    ↑(f+j : Nat) by simp only [Chart.phase]; omega,← Int.ofNat_emod] at eq
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem merge (hb : 2 ≤ b) (pack : PreTag.Packed b k w R U X)
    (left : Left b a w R U c f) (right : Right b a w R U y j)
    (one : Window b a k c x) (two : Window b a k y z)
    (sep : Apart b k c y x z) (lt : f < b^w) (rt : j < b^w)
    (hit : F b (X-f) = F b (X+j)) : False := by
  have low := left pack one
  have high := right pack two
  have := pack.high
  have := pack.large
  have apart := sep.split one two (t:=T b k+2) (by omega) (by omega) (by omega)
  rw [show x (T b k+2)=Y b k+(X-f) by omega,high,Nat.add_assoc] at apart
  exact split_above hb (by omega) (by omega) apart hit

theorem Circuit.unequal (h : Circuit b a N P) (hb : 3 ≤ b)
    (pc : P c) (py : P y) (ny : ¬ PreTag.Zero y)
    (lt : y.lead < c.lead) (same : stamp b a c=stamp b a y) : False := by
  let budget := F b c.gain+F b y.gain+F b (y.miss-1)
  obtain ⟨w,E,R,V,J,s,size,top,trail,all⟩ := scales hb lt a (N+3) budget
  unfold budget at size
  have kind := h.kind pc
  have ne : c ≠ y := by intro bad; rw [bad] at lt; omega
  obtain ⟨f,large,small,left⟩ := s.left (c:=c) rfl (by omega) (by omega)
  obtain ⟨j,tiny,right⟩ := s.right (c:=y) rfl (h.kind py) ny (by omega) (by omega)
  have dv : b-1 ∣ f+j := by
    obtain ⟨k,hk,pack⟩ := all w (Nat.le_refl _)
    obtain ⟨x,z,one,two,_⟩ := h.separate s.hb hk pc py ne
    exact congruence s.hb pack left right one two same
  obtain ⟨q,width,room⟩ := field s.hb (by omega : 1 ≤ f) dv
  have enough : w ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
    have := s.delta
    omega
  have space := Nat.pow_le_pow_right (by omega : 0 < b) enough
  have hit := carry s.hb (by omega : 1 ≤ f) top trail (by omega) (by omega) width
  obtain ⟨k,hk,pack⟩ := all q enough
  obtain ⟨x,z,one,two,sep⟩ := h.separate s.hb hk pc py ne
  exact merge s.hb pack left right one two sep small tiny hit


/-- On each tag there is at most one mark among the misses and
strictly positive leads combined. No zero-lead restriction is used. -/
theorem Tagged.thin (h : Tagged r a N P)
    (hr : r ∈ Obstruction.rows) : Thin r.b a P := by
  intro c y pc py nc ny same
  have base := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  by_cases eq : c.lead=y.lead
  · exact h.equal hr pc py nc ny eq same
  rcases Nat.le_total c.lead y.lead with left | right
  · exact False.elim (h.unequal hb py pc nc (by omega) same.symm)
  exact False.elim (h.unequal hb pc py ny (by omega) same)


end Classification.General.PreNext

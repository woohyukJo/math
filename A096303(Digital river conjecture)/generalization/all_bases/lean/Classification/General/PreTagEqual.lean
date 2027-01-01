import Classification.General.PreTagFold

/-! The equal-lead collision. For two misses the common carry
acts on the positive offset at clock one. For positive equal
leads it acts on the first complemented deficit. -/
namespace Classification.General.PreTag
open PreTerminal Matched

variable {b k L U N a i j u v : Nat} {r : Obstruction.Row} {allow : Int → Prop}
    {P : Mark → Prop} {c y : Mark} {x : Nat → Nat}

theorem F_mod (hb : 2 ≤ b) (same : i%(b-1)=j%(b-1)) :
    F b i%(b-1)=F b j%(b-1) := by
  rw [F,F,Nat.add_mod,Nat.add_mod j,digits_mod hb,digits_mod hb,same]

theorem Window.missed (w : Window b a k c x) (hb : 2 ≤ b) (lead : c.lead=0)
    (gain : c.gain=0) (miss : c.miss=u+1) (small : u < b^(k+1))
    (offset : v+(F b u+2)=H b k+(b-1+a)) :
    x (T b k+1)=Y b k+v := by
  have state := w.state
  rw [lead,miss,gain,Nat.add_zero,Nat.sub_zero] at state
  have step := w.negative (i:=0) hb (by decide) (by simp only [Nat.add_zero]; omega) small
  simp only [Nat.add_zero] at step
  omega

theorem Window.early (w : Window b a k c x) (hb : 2 ≤ b) (lead : c.lead=j+1)
    (miss : c.miss=0) (small : c.gain < b^(k+1))
    (offset : v+(F b c.gain+(a+2+digits b j))=H b k+0) :
    x (T b k-j)=Y b k-1-v := by
  have := w.start hb lead miss small
  omega

namespace Fixed
variable (h : Fixed r.b a (Group r i) L U N P)
include h

theorem rawLabel (hr : r ∈ Obstruction.rows) (pc : P c) :
    ∃ t, raw a c % ↑(r.b-1)=label r t := by
  have base := (Obstruction.row_radix hr).1
  obtain ⟨_,lo,hi,x,_,_,_,⟨j,_,rfl⟩,phase,event⟩ := (h.same N (Nat.le_refl _) _).mp pc
  have state := event.value
  rw [Nat.pow_succ'] at state
  have eq := (raw_eq (by omega : 2 ≤ r.b) event.clock state a).trans
    (phase hi event.ord (Nat.le_refl _))
  exact ⟨hi+j,eq.trans (roll_value _ _ _)⟩

theorem rawSame (hr : r ∈ Obstruction.rows) (pc : P c) (py : P y)
    (lead : c.lead=y.lead) (same : stamp r.b a c=stamp r.b a y) :
    raw a c%↑(r.b-1)=raw a y%↑(r.b-1) := by
  obtain ⟨m,l⟩ := h.rawLabel hr pc
  obtain ⟨n,u⟩ := h.rawLabel hr py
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
    (nc : ¬ Zero c) (ny : ¬ Zero y) (lead : c.lead=y.lead)
    (same : stamp r.b a c=stamp r.b a y) : c=y := by
  unfold Zero at nc ny
  by_cases eq : c.lead=0
  · exact h.misses (u:=c.miss-1) (v:=y.miss-1) hr pc py (by omega) (by omega) same
  exact h.hits (j:=c.lead-1) hr pc py (by omega) (by omega) same

end Fixed
end Classification.General.PreTag

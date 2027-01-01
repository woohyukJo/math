import Classification.General.PreFastSeed
import Classification.General.PreFastRotation

/-! Propagate success on one tag to all tags by using one
generator selected from each interval of orders. -/
namespace Classification.General.PreFast
open Matched
open PreTerminal (Mark)

variable {r : Obstruction.Row} {D : Requests.Data} {g i N L U I d j : Nat}
    {P : Mark → Prop}

theorem entry (b L k : Nat) (hb : 2 ≤ b) : k ≤ PreTerminal.entry b L k := by
  have := Nat.le_mul_of_pos_left (k+2) (by omega : 0 < b)
  have := Nat.le_mul_of_pos_left (b*(k+2)+1) (by omega : 0 < L+1)
  unfold PreTerminal.entry
  omega

theorem propagate (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (data : Physical.Pre.FastRecords r D i g L U N P)
    (live : Live r.b g (Group r i)) (law : Families r.b g (Group r i))
    (rot : Recurs r.b r.ell I d) (hj : j%r.groups=i)
    (good : Available r.b g N P ↑(2^j*r.x:Nat)) :
    Available r.b g N P ↑(2^(r.b^I+j)*r.x:Nat) := by
  let π := (↑(2^(r.b^I+j)*r.x:Nat):Int)
  have ok : Group r i π := ⟨r.b^I+j,by rw [← Nat.mod_add_mod,
    Nat.mod_eq_zero_of_dvd (Obstruction.groups_dvd_width hr rot.1),Nat.zero_add]; exact hj,rfl⟩
  obtain ⟨H,all⟩ := law
  obtain ⟨M,one⟩ := good
  refine ⟨H+M+N+I+(r.b-1)*(d+1)+WideTrack.buffer r.b,?_⟩
  intro h hh
  have base : 2 ≤ r.b := by omega
  have high := pow_grows base h
  obtain ⟨A,size,eq,map⟩ := all (r.b^h) (by omega) _ ok
  obtain ⟨k,v,large,turn,low,cap,key⟩ := rot.choose base (by omega) (by omega) size
  have norm : Chart.Normal r.b g ⟨1,v⟩ π := by
    simp only [Chart.Normal,Chart.phase,show (2:Int)^1=2 by decide]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have first := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm)
    have mult : (↑(r.b-1:Nat):Int) ∣ ↑((r.b-1)*k:Nat) := ⟨k,Int.ofNat_mul _ _⟩
    apply Int.emod_eq_zero_of_dvd
    rw [show (v:Int)-↑(1:Nat)+↑g-1-2*π=
      ((g:Int)-2-2*π-↑A)+↑((r.b-1)*k:Nat) by omega]
    exact Int.dvd_add first mult
  obtain ⟨x,start,path⟩ := live (by decide : 1 ≤ 2) ok (by omega : WideTrack.buffer r.b ≤ v) norm
  obtain ⟨lo,y,source,attached⟩ := one k (by omega)
  have tag : PreTag.roll r.b (r.b^k) ↑(2^j*r.x:Nat)=π%↑(r.b-1) := by
    rw [PreTag.roll_value]
    apply Eq.trans _ (show PreTag.label r (r.b^I+j)=π%↑(r.b-1) by
      rw [PreTag.label,Int.ofNat_emod])
    exact PreTag.label_eq hr (by rw [← Nat.mod_add_mod,turn,Nat.mod_add_mod])
  have small := entry r.b L k base
  refine ⟨1,x,⟨Nat.le_refl _,by decide,by omega,by omega,path⟩,?_⟩
  exact feedback data (by omega : N ≤ k) ok path (by omega)
    (by rw [start]; exact map k v (by omega) cap key) ⟨j,hj,rfl⟩ tag source attached

private theorem uniform {b g i N d : Nat} {P : Mark → Prop}
    (good : ∀ j < d, j%r.groups=i → Available b g N P ↑(2^j*r.x:Nat)) :
    ∃ M, ∀ j < d, j%r.groups=i → ∀ k ≥ M, ∃ lo x,
      Source b g k ↑(2^j*r.x:Nat) lo x ∧ Attached b N P lo x := by
  induction d with
  | zero => exact ⟨0,by intros; omega⟩
  | succ d ih =>
    obtain ⟨A,first⟩ := ih (fun j l => good j (by omega))
    by_cases here : d%r.groups=i
    · obtain ⟨B,last⟩ := good d (by omega) here
      refine ⟨A+B,?_⟩
      intro j l hj k hk
      by_cases eq : j=d
      · subst j; exact last k (by omega)
      exact first j (by omega) hj k (by omega)
    exact ⟨A,fun j l hj => first j (by by_cases eq : j=d; subst j; contradiction; omega) hj⟩

theorem all_sources (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (data : Physical.Pre.FastRecords r D i g L U N P)
    (live : Live r.b g (Group r i)) (law : Families r.b g (Group r i)) :
    ∃ M, ∀ k ≥ M, ∀ p, Group r i p → ∃ lo x,
      Source r.b g k p lo x ∧ Attached r.b N P lo x := by
  obtain ⟨u,hu,start⟩ := seed hr hb data live
  obtain ⟨I,d,rot⟩ := recurring r.b (Obstruction.row_period hr).pos
  have all (n : Nat) : (n*r.b^I+u)%r.groups=i ∧
      Available r.b g N P ↑(2^(n*r.b^I+u)*r.x:Nat) := by
    induction n with
    | zero => rw [Nat.zero_mul,Nat.zero_add]; exact ⟨hu,start⟩
    | succ n ih =>
      rw [Nat.succ_mul,Nat.add_comm (n*r.b^I),Nat.add_assoc]
      exact ⟨by rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd
        (Obstruction.groups_dvd_width hr rot.1),Nat.zero_add]; exact ih.1,
        propagate hr hb data live law rot ih.1 ih.2⟩
  have each (j : Nat) (_ : j < r.ell) (hj : j%r.groups=i) :
      Available r.b g N P ↑(2^j*r.x:Nat) := by
    obtain ⟨n,eq⟩ := PreTag.reach hr rot.1 (hu.trans hj.symm)
    apply (all n).2.congr
    rw [← Int.ofNat_emod,← Int.ofNat_emod]
    exact PreTag.label_eq hr eq
  obtain ⟨M,cover⟩ := uniform each
  refine ⟨M,?_⟩
  rintro k hk _ ⟨j,hj,rfl⟩
  obtain ⟨lo,x,⟨a,b,c,e,path⟩,ready⟩ := cover (j%r.ell)
    (Nat.mod_lt _ (Obstruction.row_period hr).pos)
    (by rw [Nat.mod_mod_of_dvd _ (Obstruction.row_groups hr).2.1,hj]) k hk
  exact ⟨lo,x,⟨a,b,c,e,path.congr (by rw [← Int.ofNat_emod,← Int.ofNat_emod,
    return_mod (Obstruction.row_period hr).hit])⟩,ready⟩

end Classification.General.PreFast

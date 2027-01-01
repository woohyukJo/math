import Classification.General.PreFastPlace

/-! One successful launch in every large interval at a fixed
tag, using the stabilized successor of a nonzero-lead mark. -/
namespace Classification.General.PreFast
open PreTerminal (Mark)
open PreTag (T Y stamp)
open Matched

variable {r : Obstruction.Row} {D : Requests.Data} {g i N L U : Nat} {P : Mark → Prop}

theorem seed {R₀ : Nat} (hr : PreTag.Tower r R₀) (hb : 128 ≤ r.b)
    (data : Physical.Pre.FastRecords r D i g L U N P)
    (live : Live r.b g (Group r i)) :
    ∃ j, j%r.groups=i ∧ Available r.b g N P ↑(2^j*r.x:Nat) := by
  obtain ⟨c,pc,other⟩ := data.other
  obtain ⟨j,hj,tag⟩ := data.fixed.orbit_at hr pc
  let p : Int := ↑(2^j*r.x:Nat)
  have good : Group r i p := ⟨j,hj,rfl⟩
  have same : stamp r.b g c=p%↑(r.b-1) := by
    rw [tag,PreTag.label,Int.ofNat_emod]
  obtain ⟨M,place⟩ := places hb (data.fixed.kind pc) other g (N+3)
  obtain ⟨B,live⟩ := live
  refine ⟨j,hj,M+WideTrack.buffer r.b+B,?_⟩
  intro h large
  obtain ⟨k,hk,l,v,left,right,low,high,out⟩ := place h (by omega)
  obtain ⟨y,py,u,s,f,clock,state,path,event⟩ := (data.fixed.turn k (by omega)).next c pc
  have base : 2 ≤ r.b := by omega
  have cp := data.fixed.lead pc
  have yp := data.fixed.lead py
  have room : r.b^N+3 ≤ r.b^k := by
    have factor : 4 ≤ r.b^3 := Nat.le_trans (by decide : 4 ≤ 2^3) (Nat.pow_le_pow_left base _)
    have grow := Nat.pow_le_pow_right (by omega : 0 < r.b) hk
    rw [Nat.pow_add] at grow
    have := Nat.mul_le_mul_left (r.b^N) factor
    have := Nat.pow_pos (n:=N) (by omega : 0 < r.b)
    omega
  have endtime := event.clock
  have cut : T r.b k+r.b^k=r.b*r.b^k := by
    rw [T,← Nat.succ_mul,show (r.b-1).succ=r.b by omega]
  change u+c.lead=T r.b k at clock
  have first : T r.b k-c.lead=u := by omega
  have window : PreTag.Window r.b g k c f :=
    ⟨by omega,by rw [first]; exact state,by
      rw [first]; exact path.restrict (Nat.le_refl _) (by omega)⟩
  have start := out window
  have norm : Chart.Normal r.b g ⟨l,v⟩ p := by
    have phase := window.phase base (j:=l) (by omega)
    rw [start,same,PreTag.roll,Int.mul_emod _ (p%_),Int.emod_emod,← Int.mul_emod] at phase
    apply Eq.trans _ phase
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-↑(T r.b k),?_⟩
    have eq : Y r.b k=r.b*T r.b k := by rw [Y,T,Nat.pow_succ',Nat.mul_left_comm]
    rw [Int.mul_neg,← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (T r.b k) (by omega : 0 < r.b)
    simp only [Chart.phase]
    omega
  have := pow_grows base h
  obtain ⟨x,init,run⟩ := live right good (by omega : B ≤ v) norm
  have sub : u ≤ T r.b k+l := by omega
  have span : T r.b k+l ≤ s := by omega
  have stop : s ≤ r.b^(k+1) := by rw [Nat.pow_succ']; omega
  have final := run.copy (m:=r.b-1) (k:=k) base
    (path.restrict sub (Nat.le_refl _)) span stop (Nat.le_refl _)
    (fun t le lt => by rw [Nat.pow_succ' (n:=k+1)]; exact event.below t (Nat.le_trans sub le) lt)
    (by rw [init]; exact start)
  change f s=Y r.b k+x (s-T r.b k) at final
  have height : Y r.b k+r.b^(k+1)=r.b*r.b^(k+1) := by
    rw [Y,← Nat.succ_mul,show (r.b-1).succ=r.b by omega]
  have := event.value
  exact ⟨l,x,⟨left,right,by omega,by omega,run⟩,k,by omega,s-T r.b k,by omega,y,py,
    by rw [Nat.one_mul]; omega,by rw [Nat.one_mul]; omega⟩

end Classification.General.PreFast

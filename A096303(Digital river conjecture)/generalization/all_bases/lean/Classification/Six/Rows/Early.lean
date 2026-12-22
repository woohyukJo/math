import Classification.Six.Rows.Arrival
import Classification.Six.Rows.Retain
import Classification.Six.Rows.Cross

namespace Classification.Six.Rows

variable {h x : Nat} {f : Nat → Nat}

/-- A head start of 4Q, up to a small deficit, leaves a remaining
    distance of 2Q at coefficient seven. -/
theorem earlyThird (s : Sort.Scale h f) (g : State h f 3 3 0 x)
    (low : 4*6^(h-1)≤x+6*h+1) :
    ∃ t v : Nat, t≤2*6^(h-2)+1 ∧ v≤5*h+4 ∧
      State h f 3 1 t v ∧ Walk h 3 0 x t v := by
  have hh := s.big
  have sz : 300*(h-2)+600<6^(h-2) := Reverse.growth R _ (by omega)
  have eq : 6^(h-1)=6*6^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have size : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have gain : 5*h≤R.s (4*6^(h-1)-1)+3+15 := by
    rw [Half.prior (by decide : 0<4)];omega
  obtain ⟨j,y,time,hit,_,r⟩ := regain s (by omega) low gain (by rw [R.s_zero];omega : R.s 0≤10)
  rw [Nat.zero_add] at r
  have tag := g.tag.tagged (by unfold Label;decide : Label 3 2) (by omega)
  rw [Int.toNat_ofNat] at tag
  have ph := r.tag tag
  have u := power (h-1)
  have next : Tagged 2 7 0 j (y-4*6^(h-1)) := by
    unfold Tagged phase at ph ⊢
    omega
  obtain ⟨k,z,lim,top,p⟩ := Fast.six (by decide : 4≤7 ∧ 7≤7)
    (Half.div36 2 (by omega : 2≤h-2)) (by omega) time next
  have tgt : 2*6^(h-1)≤z := by omega
  have co : 3+R.s (4*6^(h-1))=7+R.s 0 := by
    rw [Half.scaled,R.small 4 (by decide),R.s_zero]
  obtain ⟨l,v,b,high,q⟩ := Half.lift (fun t _ => by rw [Nat.zero_add,R.s_zero,Nat.zero_add])
    (fun _ lt => Half.splitPrefix _ (by decide : Half.clean 4 2=true) lt) co lim tgt p
  rw [Nat.zero_add,Nat.add_sub_of_le hit] at q
  obtain ⟨t,u,_,e,small,_,a,walk⟩ := cross s g (by omega : l≤6^h) (by omega) (r.trans q)
  exact ⟨t,u,by omega,small,a,walk⟩

end Classification.Six.Rows

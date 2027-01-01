import Classification.General.PreFamilyCut

/-! A constant terminal deficit over five consecutive input widths suffices. There is no divisibility assumption on the centre of the interval. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

def Orders (b J V k : Nat) := J≤(b-1)*k ∧ (b-1)*k≤J+5*V
def Close (b g J V u : Nat) := (charge b g u-J).natAbs ≤ V
def Common (b g : Nat) (allow : Int → Prop) (π : Int) (J V : Nat) :=
  ∀ {k lo x}, Orders b J V k → Final b g allow π k lo x →
    ∃ u, lo≤b^k ∧ Deficit b k x u ∧ Close b g J V u ∧
      ∀ {j t y}, Orders b J V j → Final b g allow π j t y →
        t≤b^j ∧ Deficit b j y u

theorem adjust (hb : 2≤b) (hv : b≤V) (J : Nat) (π : Int) :
    ∃ A : Nat, J≤A ∧ A≤J+V ∧ (A:Int)%↑(b-1)=π%↑(b-1) := by
  let z := (π-J)%↑(b-1)
  have l : 0≤z := Int.emod_nonneg _ (by omega)
  have h : z<↑(b-1:Nat) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨J+z.toNat,by omega,by omega,?_⟩
  rw [Int.ofNat_add,Int.toNat_of_nonneg l]
  unfold z
  rw [Int.add_emod_emod,show (J:Int)+(π-J)=π by omega]

theorem family (hb : 2≤b) (hv : b≤V) (wide : (b-1)*(4*V)+V≤J)
    (same : Common b g allow π J V) :
    ∃ A : Nat, (b-1)*(4*V)≤A ∧ (A:Int)%↑(b-1)=((g:Int)-2-2*π)%↑(b-1) ∧
      ∀ k v, V≤v → v≤4*V → (b-1)*k=A+v → Sends b g allow π k v := by
  have choice : ∃ A : Nat, J≤A+V ∧ A≤J+V ∧ (A:Int)%↑(b-1)=((g:Int)-2-2*π)%↑(b-1) ∧
      ∀ {k lo x}, Orders b J V k → Final b g allow π k lo x →
        (x (b^k+1):Int)=↑(b^(k+1):Nat)+↑((b-1)*k:Nat)-A := by
    by_cases seen : ∃ k lo x, Orders b J V k ∧ Final b g allow π k lo x
    · obtain ⟨k,lo,x,h,f⟩ := seen
      obtain ⟨u,l,z,c,rest⟩ := same h f
      unfold Close at c
      have pos : 0≤charge b g u := by omega
      refine ⟨(charge b g u).toNat,by omega,by omega,?_,?_⟩
      · rw [Int.toNat_of_nonneg pos];exact z.residue hb f l
      intro j t y hj run
      obtain ⟨ord,hit⟩ := rest hj run
      rw [Int.toNat_of_nonneg pos]
      exact hit.step hb run ord
    obtain ⟨A,l,h,r⟩ := adjust hb hv J ((g:Int)-2-2*π)
    exact ⟨A,by omega,h,r,fun {k lo x} s f => (seen ⟨k,lo,x,s,f⟩).elim⟩
  obtain ⟨A,l,h,tag,all⟩ := choice
  refine ⟨A,by omega,tag,?_⟩
  intro k v lv uv key p lo x ok rot src
  have eq := all (k:=k) (lo:=lo) (x:=x) ⟨by omega,by omega⟩ ⟨p,ok,rot,src⟩
  omega

theorem families (hb : 2≤b) (cover : ∃ H, ∀ V≥H, ∀ π, allow π →
    ∃ J, (b-1)*(4*V)+V≤J ∧ Common b g allow π J V) :
    Families b g allow := by
  obtain ⟨H,get⟩ := cover
  refine ⟨H+b,?_⟩
  intro V hv π ok
  obtain ⟨J,wide,same⟩ := get V (by omega) π ok
  exact family hb (by omega) wide same

end Classification.General.PreFast

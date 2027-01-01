import Classification.General.PreExtractMove

/-! A prescribed final label determines the normalized parameter of every local word modulo b-1, even for a negative signed price. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

open PreTag (roll roll_add roll_congr)
variable {r : Obstruction.Row}

theorem double (hb : 2 ≤ b) (a : Int) (m t : Nat) (z : Int) :
    Chart.phase a ⟨t+1,PreResetInner.step b m a t z⟩%↑(b-1) =
      (2*Chart.phase a ⟨t,z⟩)%↑(b-1) := by
  have digit (n : Nat) : ((b-1 : Nat) : Int) ∣ (digits b n:Int)-n := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,
      digits_mod hb]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  simp only [Chart.phase,PreResetInner.step]
  split
  · unfold Chart.positive
    rw [show (↑z.toNat:Int)+↑(digits b z.toNat)+↑a-↑(digits b t)-↑(t+1:Nat)+↑a-1-
      2*(z-↑t+↑a-1)=((digits b z.toNat:Int)-↑z.toNat)-((digits b t:Int)-↑t) by omega]
    exact Int.dvd_sub (digit _) (digit _)
  let y := (-1-z).toNat
  have mult : (↑(b-1:Nat):Int) ∣ ↑((b-1)*m : Nat) := ⟨m,Int.ofNat_mul _ _⟩
  rw [show z+↑((b-1)*m : Nat)-1-↑(digits b y)+↑a-↑(digits b t)-↑(t+1:Nat)+↑a-1-
    2*(z-↑t+↑a-1)=↑((b-1)*m : Nat)-((digits b y:Int)-↑y)-((digits b t:Int)-↑t)
    by unfold y; omega]
  exact Int.dvd_sub (Int.dvd_sub mult (digit _)) (digit _)


def At (b h g e : Nat) (z : Nat → Int) (p : Int) :=
  ∀ t, b^(h-1)-h*h≤t → t≤b^(h-1) →
    Chart.Normal b (PreResetInner.coeff b g e) ⟨t,z t⟩ p

theorem phases (hb : 2≤b) (hl : 1≤h)
    (path : Trace b h g e M allow z) : ∃ p, allow p ∧ At b h g e z p := by
  obtain ⟨p,ok,phase⟩ := path.phase
  refine ⟨p,ok,?_⟩
  intro t low hi
  by_cases lt : t<b^(h-1)
  · exact phase t low lt
  have := Nat.pow_pos (n:=h-1) (by omega : 0<b)
  have := Nat.mul_pos hl hl
  have before : b^(h-1)-h*h≤t-1 := by omega
  have early : t-1<b^(h-1) := by omega
  have prev := phase _ before early
  rw [show t=t-1+1 by omega,path.move _ before early]
  unfold Chart.Normal at prev ⊢
  dsimp only at prev ⊢
  rw [double hb,Int.mul_emod,prev,← Int.mul_emod,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]

theorem shared (hr : r ∈ Obstruction.rows) {u p' : Int}
    (one : Group r i p) (two : Group r i p')
    (l : roll r.b t p=u) (a : roll r.b t p'=u) : p%↑(r.b-1)=p'%↑(r.b-1) := by
  obtain ⟨j,_,rfl⟩ := one
  obtain ⟨k,_,rfl⟩ := two
  rw [← Int.ofNat_emod,← Int.ofNat_emod]
  apply PreTag.cancel_label (n:=t) hr
  rw [PreTag.roll_label,PreTag.roll_label]
  rw [PreTag.roll_value] at l a
  exact l.trans a.symm

theorem both (hr : r ∈ Obstruction.rows) (hl : 1≤h)
    (one : Trace r.b h g (r.b-1-e) M (Group r i) z)
    (two : Trace r.b h g (r.b-1-e) M (Group r i) y)
    (l : finalTag r.b h g e π z) (a : finalTag r.b h g e π y) :
    ∃ p, Group r i p ∧ At r.b h g (r.b-1-e) z p ∧ At r.b h g (r.b-1-e) y p := by
  have hb : 2≤r.b := by have := (Obstruction.row_radix hr).1;omega
  obtain ⟨p,ok,ph⟩ := phases hb hl one
  obtain ⟨w,mem,f⟩ := phases hb hl two
  unfold finalTag at l a
  have eq := shared (t:=r.b^(h-1)) (u:=π%((r.b-1:Nat):Int)) hr ok mem
    ((ph _ (Nat.sub_le _ _) (Nat.le_refl _)).symm.trans l)
    ((f _ (Nat.sub_le _ _) (Nat.le_refl _)).symm.trans a)
  exact ⟨p,ok,ph,fun t left right => (f t left right).congr eq.symm⟩

end Classification.General.PreFast.Extract

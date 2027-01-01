import Classification.General.PreFamilySafe

/-! Carry the fixed mesh estimate to matched cuts with arbitrary prefixes. A miss has a constant deficit. A hit leaves enough height for the next segment. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k n l m i j J V K L d w t lo u v R M H s r q a T W S f : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace March

def fee (b : Nat) := 5*PreTrack.reserve b+1
def Start (b k j q : Nat) (x : Nat → Nat) :=
  -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*z b k j q x 0
structure Track (b k a : Nat) (allow : Int → Prop) : Prop where
  room : 2*fee b+2*b≤(b-1)*(k+1)
  cost : 1≤a
  rate : ∀ {p : Int} {f : Nat → Int},
    allow p → Chart.Normal b a ⟨0,f 0⟩ p →
    -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*f 0 →
    PreNext.Run b (k+1) a (b^k) f →
    (∀ t < b^k, f t < ↑(b^(k+1):Nat)) →
    ↑(b^(k+1):Nat)-f (b^k) ≤ ↑(fee b)

theorem tracking (price : PreTrack.Price b g a) (words : PreMesh.Words b g allow)
    (rot : Rotates (b^(meshExtra b+23)) allow) :
    ∃ K, ∀ k≥K, Track b k a allow := by
  refine ⟨2*fee b+2*b+26,?_⟩
  intro k hk
  have := price.base
  have := price.raise
  have := Nat.le_mul_of_pos_left (k+1) (by omega : 0<b-1)
  refine ⟨by omega,by omega,?_⟩
  intro p f ok norm low path small
  exact PreTrack.bounded (n:=k+1) price words rot (by unfold fee at hk;omega)
    (.inl rfl) ok norm low path small

namespace Segment
variable (h : Segment b k g j q p x)
include h

theorem farther (top : j+q<b) : Segment b k g j (q+1) p x :=
  ⟨h.hb,by have := h.cost;omega,by omega,h.clock,h.norm,h.path⟩

theorem march (top : j+q<b) (ok : allow p) (st : PreNext.Stage b a allow T W k)
    (enough : Track b k (g+q) allow) (start : Start b k j q x) :
    (∃ i<b^k, 0≤z b k j (q+1) x i) ∨ -↑(fee b)≤z b k (j+1) q x 0 := by
  by_cases hit : ∃ i<b^k, 0≤z b k j (q+1) x i
  · exact .inl hit
  have under (t : Nat) (l : t<b^k) : z b k j q x t < ↑(b^(k+1):Nat) := by
    have : z b k j (q+1) x t<0 := Int.lt_of_not_ge (fun bad => hit ⟨t,l,bad⟩)
    rw [translate] at this;omega
  have run : PreNext.Run b (k+1) (g+q) (b^k) (z b k j q x) :=
    fun t lt => h.step top lt (h.floor st start (Nat.le_of_lt lt)) (under t lt)
  have val := enough.rate (st.rot _ (Nat.dvd_mul_left _ _) p ok) h.norm0 start run under
  right
  rw [← close,translate];omega

theorem advance (top : j+q<b) (ok : allow p) (st : PreNext.Stage b a allow T W k)
    (enough : Track b k (g+q) allow) (start : Start b k j q x) :
    Start b k (j+1) q x := by
  unfold Start
  rcases h.march top ok st enough start with ⟨i,lt,hit⟩|small
  · rw [← close]
    exact (h.farther top).hit st (Nat.le_of_lt lt) hit
  have := enough.room
  omega
end Segment
end March

end Classification.General.PreFast

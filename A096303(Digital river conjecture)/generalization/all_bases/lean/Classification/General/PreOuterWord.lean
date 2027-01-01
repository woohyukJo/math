import Classification.General.PreOuterPhase

/-!
Read each long reset word on the incoming phase group. The physical
clock starts one step before a multiple of the word length.
-/
namespace Classification.General.Physical.Pre.Outer
open Matched Launch

variable {r : Obstruction.Row} {b H h q v j T i t : Nat}
  {C : Int} {X : Nat → Int} {allow : Int → Prop}

structure Word (b H L : Nat) (A : Int) (allow : Int → Prop) (x : Nat → Nat) : Prop where
  step : ∀ t, t < b^H → (x (t+1) : Int) = update b H L A t (x t)
  phase : ∃ p, allow p ∧ PortionPhase b A 0 (b^H) x p

def read (b H h q : Nat) (X : Nat → Int) (v t : Nat) :=
  (atClock b H h q v X t).toNat

theorem forward (hb : 2 ≤ b) (run : Free b h C allow X T (b^h))
    {u : Nat} {p : Int} (start : T ≤ u) (normal : Chart.Normal b C ⟨u,X u⟩ p)
    (l : u ≤ t) (hi : t ≤ b^h) : Chart.Normal b C ⟨t,X t⟩ p := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
  induction w with
  | zero => exact normal
  | succ w ih =>
    rw [← Nat.add_assoc,run.steps (u+w) (by omega) (by omega)]
    exact advance_phase hb (ih (by omega) (by omega))

theorem Grid.word (G : Grid r.b H h q v) (hr : r ∈ Obstruction.rows) (hi : i < r.groups)
    (big : 8 ≤ H) (strip : Scale.Strip r.b H h)
    (start : T ≤ origin r.b H h q v)
    (run : Free r.b h (C+j) (Group r (Obstruction.nextGroup r.table i)) X T (r.b^h))
    (live : ∀ t ≤ r.b^H, 0 ≤ atClock r.b H h q v X t) :
    Word r.b H (Scale.L r.b H h) (localPrice C j q v) (Group r i) (read r.b H h q X v) := by
  constructor
  · intro t lt
    rw [read,Int.toNat_of_nonneg (live _ lt)]
    exact G.move strip start run lt (Int.toNat_of_nonneg (live t (Nat.le_of_lt lt))).symm
  have h₁ := G.close
  have h₂ := G.room
  have h₃ := Nat.le_mul_of_pos_left (r.b^H) (show 1 ≤ v+1 by omega)
  obtain ⟨p,ok,norm⟩ := run.tag _ start (by omega)
  refine ⟨_,G.group hr big ok hi,?_⟩
  intro t _ le
  let a := origin r.b H h q v
  have base : 2 ≤ r.b := by have := G.base;omega
  have old := forward base run start norm (Nat.le_add_right _ t) (by omega)
  rw [Chart.Normal,read,Int.toNat_of_nonneg (live t le)]
  unfold Chart.Normal at old
  have two (m n : Nat) : (2:Int)^(m+n)=2^m*2^n := by
    rw [← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_pow,
      Nat.pow_add,Int.ofNat_mul]
  simp only [two] at old
  have changePhase :
      Chart.phase (localPrice C j q v) ⟨t,atClock r.b H h q v X t⟩ % ↑(r.b-1) =
        Chart.phase (C+j) ⟨a+t,X (a+t)⟩ % ↑(r.b-1) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [show Chart.phase (localPrice C j q v) ⟨t,atClock r.b H h q v X t⟩ -
        Chart.phase (C+j) ⟨a+t,X (a+t)⟩ = ↑(pivotHeight r.b H)+a+4+v-q by
          unfold Chart.phase atClock localPrice a;dsimp;omega]
    exact G.alignment
  unfold a at changePhase
  rw [changePhase,old]
  congr 1
  dsimp
  ac_rfl

theorem Grid.join (G : Grid b H h q (v+1)) (X : Nat → Int) :
    read b H h q X v 0=read b H h q X (v+1) (b^H) := by
  have next := G.follows (Nat.succ_pos _)
  rw [Nat.add_sub_cancel] at next
  rw [read,read,atClock,atClock,Nat.add_zero,next]

theorem Grid.last_value (G : Grid b H h q 0)
    (pos : 0 ≤ atClock b H h q 0 X (b^H)) :
    X (cut b h q-1)+↑(pivotHeight b H : Nat) = ↑(read b H h q X 0 (b^H)) := by
  have ready := G.close
  rw [Nat.one_mul] at ready
  rw [read,Int.toNat_of_nonneg pos,atClock,← ready,Nat.add_sub_cancel]

end Classification.General.Physical.Pre.Outer

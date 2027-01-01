import Classification.General.PreFamilyTail

/-! The two recorded launch prices supply the entire signed tail used by the reverse program. No new finite computation occurs here. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

open Physical.Pre OrderedCharge.Batch
variable {r : Obstruction.Row} {D : Requests.Data} {P Q : PreTerminal.Mark → Prop}

theorem supplied (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (speed : Speeds r D) (idx : i<r.groups)
    (fail : ¬Pass r D i)
    (records : FastRecords r D i (fastAt r D i) L u n P)
    (table : PreNext.Table r i (fastAt r D i+1) s t m Q) (hk : 0<K) :
    ∃ H, ∀ k≥H, ∀ {π lo x}, Final r.b (fastAt r D i) (Group r i) π k lo x →
      Tail r.b (fastAt r D i) k K L x := by
  have hr := row_mem mem
  have low := (fast_spec speed idx).1
  have := local_speed mem hb idx
  have := (room mem hb).1
  have price := (first_of_failure mem hb speed (high_pass hr hb) idx fail).1
  have := PreTail.low_bound (by omega : 3≤r.b)
  have cfg : PreTrack.Price r.b (fastAt r D i) (fastAt r D i+1) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,by omega,by omega,by omega⟩
  obtain ⟨A,reach⟩ := March.early hr cfg
    (PreMesh.from_failure verified checked mem hb speed idx fail records) table
  obtain ⟨B,back⟩ := Reverse.relative_bound cfg.hb 0 hk
  refine ⟨A+B+n+1,?_⟩
  intro k l π lo x f
  have st := records.stage k (by omega)
  have large : B≤level r.b k := Nat.le_trans (by omega : B≤k+1)
    (Nat.le_mul_of_pos_left _ (by omega))
  refine tail st (by omega) (back _ large) ?_ (reach _ (by omega)) f
  have enough := st.small
  have fee := PreTerminal.fresh r.b L (k+1)
  have le : level r.b k ≤ r.b*(k+1+2) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  have := Nat.div_le_self (level r.b k) K
  omega
end Sync

end Classification.General.PreFast

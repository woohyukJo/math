import Classification.General.PreCell
import Classification.General.PreNarrow

/-!
The narrow width can be used at every later block under the
observation hypothesis. This includes the zero-width case, for which
the elementary linear peak bound is sufficient.
-/
namespace Classification.General.Physical.Pre

open GroupTiming SiteTiming LinePortion Matched OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i g h j N K B q : Nat} {d a A : Int}

theorem small_tail (hr : r ∈ Obstruction.rows) (da : d ≤ a)
    (space : a-d < r.b) (cap : a ≤ ↑((r.b+2)/3 : Nat))
    (peak : LinearPeak r.b d K (Group r g))
    (unit : ∀ c, Realizes r.b c 0 (Group r g) → a ≤ c)
    (fast : ∀ c, Realizes r.b c 1 (Group r g) → a+(a-d) ≤ c) (B : Nat) :
    ∃ n, ∀ N ≥ n, ∀ h ≥ n, EndBound r g a d B N h := by
  have hb := (Obstruction.row_radix hr).1
  by_cases eq : a=d
  · subst a
    refine ⟨K*(B+1)+1,?_⟩
    intro N hn h hh A p lo hi f cheap le _ init seg ok ph
    have limit := peak cheap le seg ok ph
    have size := Nat.mul_le_mul_left K (show f lo+1 ≤ (B+1)*h by rw [Nat.succ_mul]; omega)
    have bound := Nat.mul_le_mul_right h (show K*(B+1) ≤ N by omega)
    rw [Nat.mul_assoc] at bound
    omega
  let m := (a-d).toNat
  have price : a-d = (m : Int) := by unfold m; omega
  obtain ⟨n,test⟩ := PreNarrow.uniform hb (by omega : 1 ≤ m) (by omega) price cap
    (fun _ hk => rotates_group hr hk _) peak unit (by rwa [← price]) B
  refine ⟨n+1,?_⟩
  intro N _ h hh A p lo hi f cheap le stop init seg ok ph
  have fit : B*h = B*((h-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have less := test (h-1) (by omega) cheap le stop (Nat.le_trans init (Nat.le_of_eq fit))
    seg ok ph
  exact Nat.le_trans (Nat.le_of_lt less) (Nat.le_add_right _ _)

def Thin (r : Obstruction.Row) (D : Requests.Data) (g N h : Nat) : Prop :=
  ∀ j q A, j < r.b → q < r.b → A ≤ unitAt r D g →
    EndLaw r g A h (resetHeight r D j h) (q*r.b^(h-1)) (lag r.b h (D.floorMin) A)
      (fun v => v ≤ (unitAt r D g-localFloor D g).toNat*r.b^(h-1)+N*h)

theorem speed_gap (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (prices : Speeds r D) (hg : g < r.groups) :
    ∀ c, Realizes r.b c 1 (Group r g) → unitAt r D g+(unitAt r D g-localFloor D g) ≤ c := by
  intro c line
  have raw : (↑(D.speed[g]?.getD 0) : Int) ≤ c := prices g hg _ line
  rw [local_speed mem hb hg] at raw
  have cov := Requests.record_covered mem
  have floor := min_le_floor cov hg
  have high := (unit_spec cov hg).2.1
  have cap := cap_le cov hg
  obtain ⟨top,eq⟩ := Option.isSome_iff_exists.mp (has_cap mem hb)
  have room := (cov.broad _ eq).1
  unfold Requests.Broad at room
  omega

theorem narrow (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hg : g < r.groups) :
    ∃ n, ∀ N ≥ n, ∀ h ≥ n, Thin r D g N h := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  have lo := min_le_floor cov hg
  have gap := (room mem hb).2
  have a := canonical mem peaks
  obtain ⟨floor,cap⟩ := a.range g hg
  have top := cap_le cov hg
  have maxPrice : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
  obtain ⟨K,peak⟩ := peaks g hg
  have linear : LinearPeak r.b (localFloor D g) K (Group r g) := linear_of_top hr peak
  obtain ⟨n,small⟩ := small_tail hr floor (by omega) (by omega) linear
    (a.valid g hg) (speed_gap mem hb prices hg) (input r.b K)
  refine ⟨n+10+D.C.natAbs+r.b,?_⟩
  intro N hn h hh j q A hj hq cheap p t f late le init run ok ph _
  have high : resetHeight r D j h ≤ r.b*h := by
    have size := Int.natAbs_add_le D.C (j : Int)
    change (D.C+j).natAbs ≤ D.C.natAbs+j at size
    have eq : (r.b-1)*h+h = r.b*h := by
      rw [← Nat.succ_mul,show (r.b-1).succ = r.b by omega]
    unfold resetHeight
    omega
  have lagged : lag r.b h (localFloor D g) A < t := by
    apply Nat.lt_of_le_of_lt _ late
    exact Nat.mul_le_mul_right _ (by omega)
  have full : r.b^(h-1) ≤ r.b^h - q*r.b^(h-1) := by
    have enough := Nat.mul_le_mul_right (r.b^(h-1)) hq
    rw [Nat.succ_mul,← Nat.pow_succ',show (h-1).succ=h by omega] at enough
    omega
  exact pieces hr (by omega) (by omega) cheap linear (small _ (by omega) _ (by omega))
    lagged le full (Nat.sub_le _ _) (Nat.le_trans init high) run ok ph

theorem all_narrow (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) :
    ∃ n, ∀ N ≥ n, ∀ h ≥ n, ∀ g < r.groups, Thin r D g N h := by
  have each (g : Fin r.groups) := narrow mem hb peaks prices g.isLt
  obtain ⟨n,cap⟩ := fin_bound (fun g => Classical.choose (each g))
  refine ⟨n,?_⟩
  intro N hn h hh g hg
  exact Classical.choose_spec (each ⟨g,hg⟩) N (Nat.le_trans (cap _) hn) h
    (Nat.le_trans (cap _) hh)

end Classification.General.Physical.Pre

import Classification.General.PreSmallTail

/-!
Reuse the common scalar comparison at price C+2. Lowering the
nominal cap, floor and tested price by the same amount preserves
the request. All physical line bounds then remain valid.
-/
namespace Classification.General.PreUnitDelay

open Mass LinePortion LinePrice Matched DigitBand GroupTiming Physical.Pre
open OrderedCharge.Batch

variable {q : Request} {z : Weight} {s A : Int} {allow : Int → Prop} {L : Nat}
  {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

theorem scalar (h : Scalar q z) (cap : s ≤ ↑((q.b+2)/3 : Nat))
    (eq : A-(s-↑q.h) = ↑q.u)
    (rot : ∀ k, 8 ≤ k → Rotates (q.b^k) allow)
    (peak : LinearPeak q.b (s-↑q.h) L allow)
    (unit : ∀ c, Realizes q.b c 0 allow → s ≤ c)
    (speed : ∀ c, Realizes q.b c 1 allow → s+q.p ≤ c) (K : Nat) :
    ∃ N, ∀ k ≥ N, Excludes q.b A allow 0 q.v (q.h+q.w) K k := by
  have params : Parameters q (s-↑q.h) s s A :=
    ⟨by omega,Int.le_refl _,cap,by omega,eq⟩
  let R : Rate := ⟨z.q^(q.u-q.h),z.n^(q.u-q.h)⟩
  have cost : Bound q.b z A allow R := by
    intro c v line
    have ok := line.permitted_of_peak (q:=q) (a:=s) h.shape.1 peak
      (fun hv => unit c (hv ▸ line)) (fun hv => speed c (hv ▸ line))
    have le := scalar_bound h params ok
    rw [show (s-(s-↑q.h)).toNat=q.h by omega] at le
    exact le
  have strict : Gap q.b z R 0 q.v (q.h+q.w) := by
    unfold Gap
    rw [before_zero,Nat.sub_zero]
    exact h.mass_gap (Nat.le_refl _)
  have shape := h.shape
  unfold Request.Valid at shape
  exact DigitBand.eventual (by omega) h.weight (by omega) (by omega) (by omega)
    rot cost strict K

def width (D : Requests.Data) := (D.C-D.floorMin).toNat+2

theorem guard (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups)
    (cheap : A ≤ unitAt r D i+2) (K : Nat) :
    ∃ N, ∀ k ≥ N, Excludes r.b A (Group r i) 0 (width D) (width D) K k := by
  have cov := Requests.record_covered mem
  have hr := (List.of_mem_zip mem).1
  obtain ⟨top,eq⟩ := Option.isSome_iff_exists.mp (has_cap mem hb)
  obtain ⟨z,hz⟩ := cov.support eq
  let q := (Requests.guard D).request
  have h : Scalar q z := hz
  have base : q.b = r.b := cov.shape.1
  obtain ⟨_,speed,height,offset,deadline,w⟩ :=
    (show (Requests.guard D).Exact q from (cov.broad top eq).2.2.2.2.1)
  dsimp only [Requests.guard] at speed height offset deadline w
  have cap := (unit_spec cov hi).2.1
  have top := SiteTiming.cap_le cov hi
  have maxPrice : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
  have low := min_le_floor cov hi
  obtain ⟨B,peak⟩ := peaks i hi
  have linear : LinearPeak r.b (localFloor D i) B (Group r i) := linear_of_top hr peak
  have rot (k : Nat) (hk : 8 ≤ k) : Rotates (q.b^k) (Group r i) := by
    rw [base]; exact rotates_group hr hk _
  have slow : LinearPeak q.b (A-2-↑q.h) B (Group r i) := by
    rw [base]
    intro c p lo hi x cheap' le seg ok tag
    exact linear (by omega : c ≤ localFloor D i-1) le seg ok tag
  have unit (c) (line : Realizes q.b c 0 (Group r i)) : A-2 ≤ c := by
    rw [base] at line
    have := (canonical mem peaks).valid i hi c line
    omega
  have fast (c) (line : Realizes q.b c 1 (Group r i)) : A-2+↑q.p ≤ c := by
    rw [base] at line
    have raw : (↑(D.speed[i]?.getD 0) : Int) ≤ c := prices i hi c line
    rw [local_speed mem hb hi] at raw
    omega
  have pass := scalar (A:=A) h (by rw [base]; omega) (by omega) rot slow unit fast K
  rw [base,show q.v = width D by unfold width; omega,
      show q.h+q.w = width D by unfold width; omega] at pass
  exact pass

end Classification.General.PreUnitDelay

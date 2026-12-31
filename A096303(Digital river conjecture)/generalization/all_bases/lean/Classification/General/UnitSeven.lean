import Classification.General.UnitScale

/-! For the 29 marked groups the large-order comparison now starts
at 17. Orders seven to sixteen share just one four-digit window.
The separate test of the actual losing phase is at order seven. -/
namespace Classification.General.UnitTurn

open Matched UnitPrice Physical Physical.Post

variable {b n g i : Nat} {d : Int} {allow : Int → Prop}
  {r : Obstruction.Row} {D : Requests.Data}

def Short (b : Nat) (d : Int) (allow : Int → Prop) :=
  Window b d allow 4 ((b-1)*16) ((b-1)*17) (b^7)

theorem short_scale (hb : 43 ≤ b) (cost : d ≤ 1) (rot : Rotates (b^4) allow)
    (test : Short b d allow) (low : 7 ≤ n) (high : n ≤ 16) :
    Scale b d allow n 4 ((b-1)*17) := by
  have base : 0 < b := by omega
  have eq : cap b n = (b-1)*16 := by rw [cap,Nat.max_eq_left high]
  have span := Nat.pow_le_pow_right base low
  refine ⟨hb,low,cost,by omega,?_,rot,?_,.inl (by omega),?_⟩
  · have strict := Nat.mul_lt_mul_of_pos_right (by omega : 2*(n+1)<b)
      (Nat.pow_pos (n:=5) base)
    rw [show 2*(b*(n+1)*b^4)=2*(n+1)*b^5 by rw [show b^5=b^4*b from Nat.pow_succ b 4]; ac_rfl]
    rw [← Nat.pow_succ'] at strict
    exact Nat.lt_of_lt_of_le strict (Nat.pow_le_pow_right base (by omega))
  · rw [eq]
    exact Nat.mul_le_mul_left _ (by decide)
  rw [eq]
  intro c p lo hi x le order stop init path ok phase
  obtain ⟨bound,last⟩ := test le order stop init path ok phase
  exact ⟨Nat.lt_of_lt_of_le bound span,last⟩

def aligned (r : Obstruction.Row) (D : Requests.Data) :=
  (List.range r.groups).all fun i => !needed r i || !(postWidth D (next r i) == 3) ||
    decide (r.groups ∣ r.b^4)

theorem aligned_all : rows.all (fun u => aligned u.1 u.2) = true := by decide +kernel

theorem marked_div (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) : r.groups ∣ r.b^4 := by
  have div := List.all_eq_true.mp (List.all_eq_true.mp aligned_all _ mem) i
    (List.mem_range.mpr hi)
  simpa only [use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using div

theorem turn4 (div : r.groups ∣ r.b^4) (g : Nat) :
    Rotates (r.b^4) (Group r g) := by
  rintro T hT p ⟨k,hk,rfl⟩
  have hd := Nat.dvd_trans div hT
  refine ⟨T+k,?_,?_⟩
  · rwa [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.zero_add]
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^T),Int.natCast_pow,Int.ofNat_two]

theorem small_peak (tested : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) :
    SmallPeak r.b (D.C-1-1) (Group r (next r i)) := by
  have hr := row mem
  have detail := PeakBatch.details PeakBatch.roster tested hr
    (List.mem_filter.mp mem).1 _ (next_lt hr i)
  have floor := (wide_facts mem hi use width).2.2.2
  rw [← floor]
  intro c p lo endtime x le order run ok phase init
  exact detail.small le order run ok phase init

theorem from17 (tested : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) (early : Deadlines r (D.C-1) (next r i))
    (hn : 17 ≤ n) :
    Transfer r.b (D.C-1) (Group r (next r i)) n (cap r.b n) (cap r.b (n+1)) :=
  transfer_from17 (row mem) (wide_facts mem hi use width).1 (ceiling mem hi use width)
    early (small_peak tested mem hi use width) hn

theorem from7 (tested : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) (early : Deadlines r (D.C-1) (next r i))
    (short : Short r.b (D.C-1) (Group r (next r i))) (hn : 7 ≤ n) :
    Transfer r.b (D.C-1) (Group r (next r i)) n (cap r.b n) (cap r.b (n+1)) := by
  by_cases large : 17 ≤ n
  · exact from17 tested mem hi use width early large
  have div := marked_div mem hi use width
  exact (short_scale (wide_facts mem hi use width).1 (ceiling mem hi use width)
    (turn4 div _) short hn (by omega)).transfer early

def Seed (r : Obstruction.Row) (d : Int) (g : Nat) :=
  ∃ p, Group r g p ∧ Reject r.b d p 7 (cap r.b 7)

theorem propagate7 (tested : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) (early : Deadlines r (D.C-1) (next r i))
    (short : Short r.b (D.C-1) (Group r (next r i)))
    (seed : Seed r (D.C-1) (next r i)) :
    Losses r (D.C-1) (next r i) :=
  from_seed (F:=cap r.b) (N:=7) (row mem)
    (fun _ hn => Nat.dvd_trans (marked_div mem hi use width) (Nat.pow_dvd_pow _ (by omega)))
    (fun _ => from7 tested mem hi use width early short) seed

end Classification.General.UnitTurn

import Classification.General.CenterWalk

/-! The next boundary at the highest differing digit. In the two
applications below, a large drop either contradicts the guard of
the finite scan or enters the common carry recovery theorem. -/
namespace Classification.General.Center

open WaitLevel

variable {J : Job} {b P u i Z k W B t l : Nat} {x : Nat → Int}

theorem aligned_step {a c q : Nat} (lt : a < c) (l : q ∣ a) (r : q ∣ c) :
    a+q ≤ c := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub r l)
  omega

theorem order_space (hb : 11 ≤ b) (hl : 3 ≤ l) :
    (b-1)*l+b ≤ b^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases first : l+1=3
    · rw [first]; change _ ≤ Q b; have := Q_big hb; omega
    have prev := ih (by omega)
    have large := Nat.mul_le_mul_left (b^l) (by omega : 2 ≤ b)
    rw [Nat.mul_succ,Nat.pow_succ]
    omega

structure Drop (J : Job) (t : Nat) (x : Nat → Int) (W l : Nat) : Prop where
  order : Exact J.b W l
  after : t < W
  inside : ↑W ≤ x t
  loss : x t + 1 + J.a - ↑((J.b-1)*l : Nat) ≤ x (t+1)

variable (d : Path J P u i x)
include d

theorem Path.cross (point : Point J P u i x t) (bound : J.b^k ∣ B)
    (span : t < B) (active : ↑B ≤ x t) :
    ∃ W l, Drop J t x W l ∧ k ≤ l := by
  have hb := d.base
  have base : 2 ≤ J.b := by omega
  have pos := point.positive
  have cap := d.below t point.started point.time
  have step := d.step t point.started (by omega) pos
  obtain ⟨l,p,hp,unit,after,close,low,same,small⟩ :=
    Barrier.highest_boundary base (by omega : t < (x t).toNat)
  have ge : k ≤ l := by
    by_cases lt : l < k
    · have div := Nat.dvd_trans (Nat.pow_dvd_pow J.b lt) bound
      have big : 0 < J.b^(l+1) := Nat.pow_pos (by omega)
      have prior : t / J.b^(l+1) < B / J.b^(l+1) :=
        (Nat.div_lt_iff_lt_mul big).mpr (by rw [Nat.div_mul_cancel div]; exact span)
      rw [same] at prior
      have out := (Nat.div_lt_iff_lt_mul big).mp prior
      rw [Nat.div_mul_cancel div] at out
      omega
    omega
  let W := p*J.b^l
  have order : Exact J.b W l := ⟨p,hp,unit,rfl⟩
  have clock := order.digits_before base after close
  have price : digits J.b W ≤ digits J.b (x t).toNat := by
    unfold W
    rwa [digits_shift base]
  unfold Chart.positive at step
  change W ≤ _ at low
  exact ⟨W,l,⟨order,after,by omega,by omega⟩,ge⟩

theorem Path.recover_place (point : Point J P u i x t) (drop : Drop J t x W l)
    (deep : 16 ≤ l) (cheap : x (t+1) ≤ (t:Int)+Q J.b-J.b) (cross : x (t+1) < ↑W) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  have hb := d.base
  have base : 2 ≤ J.b := by omega
  have cost := d.price
  have space := order_space hb (by omega : 3 ≤ l)
  have loss := drop.loss
  have low := drop.inside
  have after := drop.after
  have cap := d.below _ point.started point.time
  have high := Nat.dvd_trans (Nat.pow_dvd_pow _ deep) drop.order.dvd
  have room := aligned_step (by omega : W < P) high d.target
  have enough := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 1 ≤ 16)
  rw [Nat.pow_one] at enough
  have stop : W+J.b ≤ P := by omega
  have step (j) (lj : t ≤ j) (uj : j < W+J.b) (pos : 0 ≤ x j) :
      x (j+1) = Chart.positive J.b (J.a+↑(0:Nat)) j (x j).toNat := by
    have start := point.started
    simpa using d.step _ (by omega : u ≤ j) (by omega) pos
  have recover : ∃ s, W ≤ s ∧ s ≤ W+J.b ∧ (W:Int) ≤ x s+↑(0:Nat) ∧
      ∀ j, t ≤ j → j ≤ s → 0 ≤ x j :=
    d.recover (x:=x) (k:=l) (W:=W) (t:=t) (i:=i) (η:=0)
      deep drop.order.dvd (drop.order.next base) after
      (by change W ≤ t+((J.b-1)*l+Q J.b); omega)
      (by change 0 < J.b; omega) point.positive (by omega)
      (by change x t+↑(0:Nat) < ↑W+↑(J.b^l : Nat); omega) (by omega)
      (by simpa [Job.row,Job.label] using point.normal) step
  obtain ⟨s,start,endtime,up,pos⟩ := recover
  have pt := d.advance point (by omega : t ≤ s) (by omega) pos
  exact ⟨s,by omega,d.high pt high (by omega) start endtime (by omega)⟩

theorem Path.from_above (point : Point J P u i x t) (site : Site J P Z k t)
    (large : (Z:Int)+Q J.b ≤ x t)
    (low : x (t+1)-Z ≤ ↑(Q J.b)-17*↑(J.b-1 : Nat))
    (cheap : x (t+1) ≤ (t:Int)+Q J.b-J.b) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  have hb := d.base
  have cost := d.price
  have start := site.lower
  have stop := site.high
  have short := (halves hb).2.2.1
  have width := splitQ J.b
  obtain ⟨W,l,drop,lev⟩ := d.cross point (k:=3) (B:=Z+Q J.b)
    (Nat.dvd_add site.anchor.cell (Nat.dvd_refl _)) (by omega) (by omega)
  have after := drop.after
  have loss := drop.loss
  have deep : 16 ≤ l := by
    by_cases small : l ≤ 15
    · have := Nat.mul_le_mul_left (J.b-1) small; omega
    omega
  have aligned : Q J.b ∣ W := Nat.dvd_trans (Nat.pow_dvd_pow _ lev) drop.order.dvd
  have next : Z < W := by
    by_cases same : W=Z
    · subst W
      exact (site.anchor.small (by omega) site.low after
        (Nat.dvd_trans (Nat.pow_dvd_pow _ deep) drop.order.dvd)).elim
    by_cases before : W < Z
    · have := aligned_step before aligned site.anchor.cell; omega
    omega
  have clear := aligned_step next site.anchor.cell aligned
  exact d.recover_place point drop deep cheap (by omega)

end Classification.General.Center

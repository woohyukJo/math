import Classification.General.MissPredecessor
import Classification.General.LowerTiming

/-!
A common endpoint alternative for the ordinary and wide groups. For sufficiently large
k, at the first cut Q=b^k a portion has either reached the launch
window or fallen behind by more than the cost of the whole delay.
In the first case it follows every later simple cut. In the second,
its excess over Q is bounded by W cells plus a linear allowance.
-/

namespace Classification.General.CutGap

open Projection Matched Launch Physical

variable {b k lo n U L K I M H : Nat} {W l : Nat} {a d p : Int} {x : Nat → Nat} {allow : Int → Prop}

/-- Only the order, never the incoming phase or the path, enters
the threshold after which the exceptional sets are empty. -/
theorem no_exceptions (stages : ∀ k ≥ H, Stage b U L K I M W a d allow k) :
    ∃ H' ≥ H, ∀ k ≥ H', ∀ y, ¬ ExceptionAt b U a allow k y := by
  apply disappear (M:=fun k => gap b U (k+1))
  · refine ⟨List.range (gap b U (H+2)+1),?_⟩
    intro y bad
    exact List.mem_range.mpr (Nat.lt_succ_of_le bad.2.1)
  · intro k hk y bad
    have hb := (stages k hk).kit.base
    exact Nat.le_trans (threshold_ge (by omega) k) (Nat.le_of_lt bad.1)
  · intro k hk
    exact ⟨nextGap b k a,fun _ bad => (stages k hk).predecessor bad⟩
  · intro k hk y bad small
    exact (stages k hk).inherit_gap bad small

/-- Every later digit endpoint lies in the launch window, provided
the first one does. The full-height upper bound rules out a watched
level of order greater than k. -/
theorem Lane.follow (path : Lane b (k+1) a allow lo (n*b^k) x p)
    (kit : Kit b k I M a allow) (high : (Reverse.margin b : Int) ≤ a+↑(b-1 : Nat))
    (two : 2 ≤ n) (small : n < b) (start : lo ≤ b^k)
    (init : WaitLevel.Close b (b^k) k (x (b^k))) :
    WaitLevel.Close b (n*b^k) k (x (n*b^k)) := by
  have hb := kit.base
  have pivot : WaitLevel.Exact b (b^k) k := by
    simpa only [Nat.one_mul] using
      (WaitLevel.Exact.simple (k:=k) (Nat.le_refl 1) (by omega : 1 < b))
  have reach := Nat.mul_le_mul_right (b^k) two
  have fit : n*b^k < b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by omega))
  obtain ⟨_,Y,j,ge,lt,order,exactLevel,close⟩ :=
    kit.propagate (U:=0) (B:=b^k) (k:=k) (E:=n*b^k) path.free (by rw [digits_zero]; omega) high
      (Nat.dvd_zero _) (.inr pivot) (Nat.le_refl _) (by omega) (by omega)
      (by omega) (Nat.dvd_mul_left _ _) fit (.inl (by rwa [Nat.zero_add]))
  have eq : j = k := by
    by_cases large : k+1 ≤ j
    · have := Nat.pow_le_pow_right (by omega : 0 < b) large
      have := exactLevel.lower
      omega
    omega
  rw [eq,Nat.zero_add] at close
  unfold WaitLevel.Close at *
  omega

/-- Small starts need only one test at the first cut. If the entry
itself is after Q, the same large-gap estimate applies at entry. -/
theorem Stage.first_cut (st : Stage b U L K I M W a d allow k)
    (clear : ∀ y, ¬ ExceptionAt b U a allow k y)
    (path : Lane b (k+1) a allow lo (n*b^k) x p)
    (init : x lo ≤ square k) (one : 1 ≤ n) :
    (lo ≤ b^k ∧ WaitLevel.Close b (b^k) k (x (b^k))) ∨
      x (max lo (b^k)) + gap b U (k+1) < b^k := by
  have hb := st.kit.base
  by_cases start : lo ≤ b^k
  · rw [Nat.max_eq_right start]
    by_cases good : WaitLevel.Close b (b^k) k (x (b^k))
    · exact .inl ⟨start,good⟩
    right
    apply Nat.lt_of_not_ge
    intro near
    have reach : b^k ≤ n*b^k := Nat.le_mul_of_pos_left _ one
    have below (t) (low : lo ≤ t) (before : t ≤ b^k) : x t < b^k := by
      have := path.no_cross (j:=1) st.kit.wait (by decide) (by omega)
        (by rwa [Nat.one_mul]) (by rwa [Nat.one_mul]) low (by rw [Nat.one_mul]; omega)
        (by rwa [Nat.one_mul])
      rwa [Nat.one_mul] at this
    have exactCut : Lane b k a allow lo (b^k) x p :=
      ⟨start,init,path.exact.restrict (Nat.le_refl _) reach,path.ok,
        path.phase.restrict (Nat.le_refl _) reach,below⟩
    have eq := Nat.add_sub_of_le (Nat.le_of_lt (below _ start (Nat.le_refl _)))
    exact clear _ ⟨Nat.lt_of_not_ge (fun le => good ((close_iff eq).mpr le)),
      Nat.le_trans (by omega : b^k-x (b^k) ≤ gap b U (k+1)) (gap_mono b U (by omega)),
      lo,x,p,exactCut,eq⟩
  right
  rw [Nat.max_eq_left (by omega : b^k ≤ lo)]
  have := path.small
  have room : square (k+1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k := st.space
  have := gap_mono b U (by omega : k+1 ≤ k+1+2)
  omega

theorem Stage.terminal (st : Stage b U L K I M W a d allow k)
    (clear : ∀ y, ¬ ExceptionAt b U a allow k y)
    (high : (Reverse.margin b : Int) ≤ a+↑(b-1 : Nat))
    (two : 2 ≤ n) (small : n < b)
    (path : Lane b (k+1) a allow lo (n*b^k) x p)
    (init : x lo ≤ square k) :
    Terminal b (k+1) n (W+1) l (L*(b+1)) (x (n*b^k)) := by
  have hb := st.kit.base
  rcases st.first_cut clear path init (by omega) with ⟨started,close⟩|far
  · right
    have target := path.follow st.kit high two small started close
    change 2*n*b^k ≤ 2*x (n*b^k)+2*l*b^k+3*((b-1)*(k+1))
    rw [Nat.mul_assoc 2 n,Nat.mul_succ (b-1)]
    unfold WaitLevel.Close at target
    omega
  left
  have endtime : n*b^k ≤ b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt small)
  have bound := below_pace (q:=1) (k:=k) (by omega) (Nat.succ_pos k) st.coeff st.delay st.kit.rotates
    path.top path.ok path.phase path.order endtime
    (by omega) (Nat.mul_le_mul_right _ (by omega)) (by simpa only [Nat.one_mul] using far)
  have le : b*(k+1)+1 ≤ (b+1)*(k+1) := by rw [Nat.succ_mul]; omega
  have cmp := Nat.mul_le_mul_left L le
  rw [← Nat.mul_assoc] at cmp
  change x (n*b^k) ≤ 1*b^k+(W*b^k+L*(b*(k+1)+1)) at bound
  change x (n*b^k) ≤ (W+1)*b^k + L*(b+1)*(k+1)
  rw [Nat.succ_mul]
  rw [Nat.one_mul] at bound
  omega

/-- One extra factor b in the cubic bound leaves a full smaller
cell for the nonconstant error at the penultimate cut. -/
theorem pivot_room (hb : 3 ≤ b) (hk : 1 ≤ k) (width : W ≤ 2)
    (space : Space b (b*U) (b*L) (k+1)) :
    W*b^(k-1)+L*(b*(k+1)+1)+gap b U (k+1+2) < b^k := by
  have ample : b*(L*(b*(k+1)+1)+gap b U (k+1+2)) < b^k := by
    unfold Space gap at space
    rw [Nat.add_sub_cancel] at space
    rw [Nat.mul_add,← Nat.mul_assoc, gap,← Nat.mul_assoc]
    omega
  have eq : b*b^(k-1) = b^k := by rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  have small := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_eq ample eq.symm)
  have room := Nat.mul_le_mul_right (b^(k-1)) (by omega : W+1 ≤ b)
  rw [Nat.succ_mul,eq] at room
  omega

/-- W is the number of whole cells allowed beyond the first cut.
The same exceptional-set descent works for both choices of W. -/
theorem split_pace {r : Obstruction.Row} {g : Nat}
    (hr : r ∈ Obstruction.rows)
    (ctrl : ∀ j ≥ H, Control r.b j K a d (Group r g))
    (early : Launch.Early r.b a (Group r g))
    (high : (Reverse.margin r.b : Int) ≤ a+↑(r.b-1 : Nat))
    (width : W ≤ 2) (wait : Pace r.b a (Group r g) U L W) (l : Nat) :
    SplitEnds r g a (W+1) l := by
  have hb := (Obstruction.row_radix hr).1
  have rot : ∀ j, 8 ≤ j → Rotates (r.b^j) (Group r g) := fun _ hj => rotates_group hr hj g
  obtain ⟨I,M,P,kits⟩ := early.kits hb rot
  obtain ⟨S,space⟩ := eventually_space (by omega : 2 ≤ r.b) U L
  obtain ⟨T,room⟩ := eventually_space (by omega : 2 ≤ r.b) (r.b*U) (r.b*L)
  let N := H+P+S+T+a.toNat+1
  have stages (k) (hk : N ≤ k) : Stage r.b U L K I M W a d (Group r g) k := by
    unfold N at hk
    exact ⟨by omega,by omega,space _ (by omega),kits _ (by omega),ctrl _ (by omega),wait,
      pivot_room (by omega) (by omega) width (room _ (by omega))⟩
  obtain ⟨Z,nz,clear⟩ := no_exceptions stages
  refine ⟨L*(r.b+1),Z+2*r.b+1,?_⟩
  rintro (_|k) hh n two small
  · omega
  intro p lo x _ le init run ok phase below
  have fit : r.b*(k+1) ≤ square k := by
    have := Nat.mul_le_mul_right k (by omega : 2*r.b ≤ k)
    rw [Nat.mul_assoc] at this
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right r.b (by omega : 0 < k)
    unfold square
    omega
  have mono : square k ≤ square (k+1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k)
  have path : Lane r.b (k+1) a (Group r g) lo (n*r.b^k) x p :=
    ⟨le,Nat.le_trans init (Nat.le_trans fit mono),run,ok,phase,below⟩
  exact (stages k (by omega)).terminal (clear k (by omega)) high two small path
    (Nat.le_trans init fit)

/-- The marked width-one alternative uses only the groupwise early
condition at a, the lower-coefficient growth estimate, and the timing
exclusion at a. -/
theorem split_ordinary {r : Obstruction.Row} {g : Nat}
    (hr : r ∈ Obstruction.rows)
    (ctrl : ∀ j ≥ H, Control r.b j K a a (Group r g))
    (early : Launch.Early r.b a (Group r g))
    (high : (Reverse.margin r.b : Int) ≤ a+↑(r.b-1 : Nat))
    (cost : a ≤ ↑(r.b-1 : Nat)) :
    SplitEnds r g a 1 0 := by
  have hb := (Obstruction.row_radix hr).1
  have rot : ∀ j, 8 ≤ j → Rotates (r.b^j) (Group r g) := fun _ hj => rotates_group hr hj g
  obtain ⟨U,L,wait⟩ := delay (by omega) (ctrl H (Nat.le_refl _)).peak rot cost
  exact split_pace hr ctrl early high (by decide : 0 ≤ 2) wait.pace 0

end Classification.General.CutGap

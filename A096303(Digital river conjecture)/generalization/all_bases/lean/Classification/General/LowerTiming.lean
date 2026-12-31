import Classification.General.DirectRoute

/-!
A timing exclusion at C also works at every coefficient a between
the group floor d and C. To translate a hypothetical fast hit, add
(C-a) small cells to its clock and undo that rotation of the group.
The translated deadline is exactly the existing deadline at C.
-/
namespace Classification.General.Matched

variable {r : Obstruction.Row} {C a d : Int} {g n : Nat}

theorem Early.decrease (src : Early r.b n C d (Group r g))
    (hr : r ∈ Obstruction.rows) (hn : 8 ≤ n)
    (lo : d ≤ a) (hi : a ≤ C) (room : C+2-d ≤ r.b) :
    Early r.b n a d (Group r g) := by
  intro l h x τ w p hit small ok phase
  apply Nat.lt_of_not_ge
  intro fast
  have := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  let m := (C-a).toNat
  let T := m*r.b^n
  have shift : a+m = C := by unfold m; omega
  have hm : m < r.b := by omega
  have width : r.b^(n+1) = r.b*r.b^n := Nat.pow_succ'
  have endtime : T+h ≤ (C+2-d).toNat*r.b^n := by
    rw [show (C+2-d).toNat = m+(a+2-d).toNat by omega,Nat.add_mul]
    exact Nat.add_le_add_left fast T
  have stop : T+h ≤ r.b^(n+1) := by
    rw [width]
    exact Nat.le_trans endtime (Nat.mul_le_mul_right _ (by omega))
  have mult : r.b^n ∣ T := Nat.dvd_mul_left _ _
  obtain ⟨q,allowed,rot⟩ := rotate_back hr ok
    (Nat.dvd_trans (Obstruction.groups_dvd_width hr hn) mult)
  have add (t) (low : T+l ≤ t) (high : t < T+h) :
      digits r.b t = digits r.b T + digits r.b (t-T) := by
    have eq := digits_top (q:=m) (h:=n+1) (t:=t-T) hb (by omega)
      (by change T+(t-T)<_; omega)
    change digits r.b (T+(t-T)) = _ at eq
    rw [Nat.add_sub_of_le (by omega : T ≤ t)] at eq
    rw [eq,show digits r.b T = m by rw [show T=m*r.b^n from rfl,digits_shift hb,
      digits_small hb m hm]]
  obtain ⟨path,norm⟩ := delay_by hb hit.portion phase add rot
  have cost : a+digits r.b T = C := by
    unfold T
    rwa [digits_shift hb,digits_small hb m hm]
  rw [cost] at path norm
  let y := fun t => x (t-T)
  have hy (t : Nat) : y (T+t) = x t := by simp only [y,Nat.add_sub_cancel_left]
  have moved : PortionHit r.b C (r.b^(n+1)) (T+l) (T+h) y (r.b^(n+1)-(T+h)) w := by
    refine ⟨Nat.add_lt_add_left hit.nonempty _,path,?_,Nat.add_sub_of_le stop,?_⟩
    · intro t hl hh
      exact hit.below _ (by omega : l ≤ t-T) (by omega)
    rw [hy,hit.hit]
  have early := src moved (by rw [hy]; exact small) allowed norm
  exact Nat.not_lt.mpr endtime early

end Classification.General.Matched

namespace Classification.General.Physical.Post

open GroupTiming OrderedCharge.Batch Matched

variable {r : Obstruction.Row} {D : Requests.Data} {g : Nat} {a : Int}

/-- No additional timing requests are needed at the lower exit
coefficients of the post-hold argument. -/
theorem controls (mem : (r,D) ∈ rows) (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (hg : g < r.groups) (lo : localFloor D g ≤ a) (hi : a ≤ D.C) :
    ∃ K H, ∀ n ≥ H, Control r.b n K a (localFloor D g) (Group r g) := by
  have hr := row mem
  have ok := covered mem
  have hb := (Obstruction.row_radix hr).1
  have B := bounds mem peaks speed
  obtain ⟨N,source⟩ := EarlyTiming.group_early hr ok hg (B.early hr ok hg)
  have base : EarlyTiming.floor D g = localFloor D g := by
    simp [EarlyTiming.floor,no_cap mem,localFloor]
  rw [base] at source
  obtain ⟨K,peak⟩ := B.linear hr hg
  obtain ⟨L,budget⟩ := eventual_room (by omega : 2 ≤ r.b) a K
  have room := (post_room hr ok hg (Nat.zero_le _)).1
  refine ⟨K,N+L+8,?_⟩
  intro n hn
  obtain ⟨small,fit⟩ := budget n (by omega)
  exact ⟨by omega,small,fit,rotates_group hr (by omega) g,
    Early.decrease (source n (by omega)) hr (by omega) lo hi (by omega),peak⟩

end Classification.General.Physical.Post

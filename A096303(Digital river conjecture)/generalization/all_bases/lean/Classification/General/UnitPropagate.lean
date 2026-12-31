import Classification.General.UnitFirst

/-! Persistence of a missing unit cell at all sufficiently large orders.
The thresholds in this file are existential. In particular the lemma
does not assert that order seven is already above them. -/
namespace Classification.General.UnitTurn

open Matched CutGap Projection

variable {b n H K U L : Nat} {d : Int} {allow : Int → Prop}
  {r : Obstruction.Row} {g : Nat}

theorem final_interval (hb : 6 ≤ b) (cost : d ≤ 1) (wait : Delay b d allow U L)
    (rot : Rotates (b^n) allow) (fit : Space b (2*U) L (n+1)) :
    Final b d allow n := by
  intro p lo hi x order stop two short seg ok phase
  have room : L*(b*(n+1)+1)+2*gap b U (n+1) < b^n := by
    have more := gap_mono b U (by omega : n+1 ≤ n+1+2)
    unfold Space at fit
    rw [Nat.add_sub_cancel,gap,Nat.mul_assoc] at fit
    unfold gap at *
    omega
  have small := below (h:=n+1) (by omega : 2 ≤ b) (Nat.succ_pos n) (by omega) wait rot
    seg ok phase order stop (q:=2) two
    (by rw [Nat.add_sub_cancel]; omega)
  rw [Nat.add_sub_cancel] at small
  have over := Nat.mul_le_mul_right (b^n) hb
  rw [Nat.pow_succ'] at stop ⊢
  omega

theorem eventually_transfer (hb : 6 ≤ b) (cost : d ≤ 1)
    (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (ctrl : ∀ k ≥ H, Control b k K d d allow) :
    ∃ N, ∀ n ≥ N, Transfer b d allow n ((b-1)*n) ((b-1)*(n+1)) := by
  have base : 2 ≤ b := by omega
  obtain ⟨U,L,wait⟩ := delay base (ctrl H (Nat.le_refl _)).peak rot (by omega)
  obtain ⟨T,clear⟩ := eventually_space base (2*U) L
  obtain ⟨J,lim⟩ := fit base K
  refine ⟨H+T+J+b+9,?_⟩
  rintro (_|k) hk
  · omega
  have cfg := ctrl k (by omega)
  have small : (b-1)*(k+2) ≤ square (k+2) := Nat.mul_le_mul_right _ (by omega : b-1 ≤ k+2)
  have grow := Nat.mul_le_mul_left (b-1) (by omega : k+1 ≤ k+2)
  have bound := cfg.fit
  obtain ⟨j,size,room⟩ := lim k (by omega)
  exact ⟨by omega,cost,Nat.le_refl _,by omega,Nat.lt_of_le_of_lt small bound,
    first (by omega) cost cfg small size room,
    final_interval hb cost wait (rot _ (by omega)) (clear _ (by omega))⟩

def Failed (r : Obstruction.Row) (d : Int) (g n : Nat) :=
  ∃ p, Group r g p ∧ Loss r.b d p n

theorem persist (hr : r ∈ Obstruction.rows) (hn : 8 ≤ n)
    (step : Transfer r.b d (Group r g) n ((r.b-1)*n) ((r.b-1)*(n+1)))
    (bad : Failed r d g n) : Failed r d g (n+1) := by
  obtain ⟨q,group,test⟩ := bad
  obtain ⟨p,ok,tag⟩ := rotate_back hr group (Obstruction.groups_dvd_width hr hn)
  exact ⟨p,ok,step.advance test ok tag⟩

theorem eventually_persistent (hr : r ∈ Obstruction.rows) (cost : d ≤ 1)
    (ctrl : ∀ k ≥ H, Control r.b k K d d (Group r g)) :
    ∃ N, ∀ n ≥ N, Failed r d g n → ∀ j ≥ n, Failed r d g j := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨N,step⟩ := eventually_transfer (by omega : 6 ≤ r.b) cost
    (fun j hj => rotates_group hr hj _) ctrl
  refine ⟨N+8,?_⟩
  intro n hn loss j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : j+1 = n
    · rwa [eq]
    exact persist hr (by omega) (step j (by omega)) (ih (by omega))

/-- For these coefficients it suffices to have losses along an
unbounded subsequence. There is no uniformity in the phase. -/
theorem cofinal_iff (hr : r ∈ Obstruction.rows) (cost : d ≤ 1)
    (ctrl : ∀ k ≥ H, Control r.b k K d d (Group r g)) :
    (∀ N, ∃ n ≥ N, Failed r d g n) ↔ Losses r d g := by
  constructor
  · intro often
    obtain ⟨N,stable⟩ := eventually_persistent hr cost ctrl
    obtain ⟨n,hn,loss⟩ := often N
    exact ⟨n,stable n hn loss⟩
  rintro ⟨N,all⟩ M
  exact ⟨M+N,by omega,all _ (by omega)⟩

end Classification.General.UnitTurn

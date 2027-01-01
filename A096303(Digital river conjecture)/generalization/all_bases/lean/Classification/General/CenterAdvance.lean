import Classification.General.CenterTarget

/-! From a center to its successor. Full cells need only their
left endpoint. A large center is approached strictly early, so the
target itself cannot occur as such an intermediate center. -/
namespace Classification.General.Center

open WaitLevel

variable {J : Job} {P u i Z k t : Nat} {x : Nat → Int}

variable (d : Path J P u i x)
include d

theorem Path.climb (pt : Point J P u i x t) (align : J.b^16 ∣ Z) (lt : Z < P)
    (start : Z ≤ t+U J.b) (stop : t < Z) (above : ↑Z ≤ x t) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  have hb := d.base
  have space := halves hb
  have width := splitQ J.b
  generalize eq : Z-t=n
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases fell : x (t+1) < ↑Z
    · obtain ⟨W,l,drop,deep⟩ := d.cross pt align stop above
      have after := drop.after
      have div := Nat.dvd_trans (Nat.pow_dvd_pow _ deep) drop.order.dvd
      have next : Z ≤ W := by
        by_cases small : W < Z
        · have := aligned_step small div align
          have := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 16)
          unfold Q at *
          omega
        omega
      exact d.recover_place pt drop deep (by omega) (by omega)
    have next := d.one pt (by omega) (by omega)
    by_cases atCenter : t+1=Z
    · exact ⟨t+1,by omega,d.high next align lt (by omega) (by omega) (by omega)⟩
    obtain ⟨s,h,good⟩ := ih next (by omega) (by omega) (by omega) (by omega)
    exact ⟨s,by omega,good⟩

theorem Path.left (point : Point J P u i x t) (aligned : Q J.b ∣ Z)
    (clock : t+U J.b = Z) (cap : Z ≤ P)
    (entry : -↑(U J.b)+J.offset (J.index i Z) ≤ x t-Z) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  have hb := d.base
  have base : 2 ≤ J.b := by omega
  have split := halves hb
  by_cases high : J.b^16 ∣ Z
  · obtain ⟨j,early,before,start,above⟩ := d.reach_center point aligned cap clock entry
    have := d.below j start.started start.time
    obtain ⟨s,next,good⟩ := d.climb start high (by omega) (by omega) before above
    exact ⟨s,by omega,good⟩
  obtain ⟨l,order,exactly⟩ := Exact.of_dvd base (by omega : 0 < Z) (k:=3) aligned
  have small : l < 16 := by
    apply Nat.lt_of_not_ge
    exact fun ge => high (Nat.dvd_trans (Nat.pow_dvd_pow _ ge) exactly.dvd)
  have lt : Z < P := by
    by_cases eq : Z=P
    · rw [eq] at high; exact (high d.target).elim
    omega
  have site : Site J P Z l t :=
    ⟨.inl ⟨order,small,exactly⟩,lt,by rw [beginAt,if_neg (by omega : l ≠ 16)]; omega,
      by omega⟩
  have tests := d.at_center d.group aligned
  have good := enter_safe (tests.pass l order (by omega)) (by omega) tests.offset.1 entry
  exact d.interior point site (by omega) (by rwa [show (↑t-Z : Int) = -↑(U J.b) by omega])

theorem Path.move (place : Placed J P u i x t) :
    ∃ s, t < s ∧ Placed J P u i x s := by
  obtain ⟨pt,Z,k,site,safe⟩ := place
  have high := site.high
  by_cases before : (↑t-Z : Int) < V J.b
  · exact d.interior pt site before safe
  have boundary : (↑t-Z : Int) = V J.b := by omega
  have eq := d.aligned Z pt.normal
  rw [boundary] at safe eq
  have hb := d.base
  have exit := exit_safe (by omega) safe eq
  rw [shifted_offset] at exit
  have width := splitQ J.b
  exact d.left pt (Nat.dvd_add site.anchor.cell (Nat.dvd_refl _))
    (by omega) (site.next_limit d.target) (by omega)

theorem Path.no_place (place : Placed J P u i x t) : False := by
  generalize eq : P-t=n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    obtain ⟨s,lt,next⟩ := d.move place
    have := next.1.time
    exact ih (P-s) (by omega) next rfl

end Classification.General.Center

import Classification.General.CenterAdvance

/-! Sufficiently large starts can be arbitrary at any of the fixed
initial clocks. Thus the initial clock bound I may be shared with
the signed-word proof for the other groups of the row. -/
namespace Classification.General.Center

open WaitLevel

def Job.labels (J : Job) (p : Int) := ∃ i, i%J.groups=J.g ∧ p=J.label i

variable {J : Job} {P u i I h t : Nat} {x : Nat → Int}

theorem Path.contradiction (d : Path J P u i x) (pt : Point J P u i x u)
    (room : u+Q J.b < P) (start : u ≤ 1 ∨ ↑u+2*↑(Q J.b : Nat) ≤ x u) : False := by
  have hb := d.base
  have base : 2 ≤ J.b := by omega
  have split := splitQ J.b
  have size := halves hb
  rcases start with tiny|large
  · exact d.no_place (d.high pt (Z:=0) (Nat.dvd_zero _)
      (by omega) (by omega) (by omega) (by have := pt.positive; omega))
  let Z := Q J.b*((u+U J.b)/Q J.b)
  have align : Q J.b ∣ Z := Nat.dvd_mul_right _ _
  have low : Z ≤ u+U J.b := Nat.mul_div_le _ _
  have high : u ≤ Z+V J.b := by
    have := Nat.mod_add_div (u+U J.b) (Q J.b)
    have := Nat.mod_lt (u+U J.b) (by omega : 0 < Q J.b)
    unfold Z
    omega
  have lt : Z < P := by omega
  have make (k : Nat) (anchor : Anchor J.b Z k)
      (l : beginAt J.b k ≤ (↑u-Z : Int)) : False := by
    have tests := (d.at_center d.group align).pass k anchor.lo anchor.hi
    have site : Site J P Z k u := ⟨anchor,lt,l,by omega⟩
    exact d.no_place ⟨pt,Z,k,site,above_safe hb tests l site.high (by omega)⟩
  by_cases deep : J.b^16 ∣ Z
  · by_cases before : u < Z
    · obtain ⟨j,_,placed⟩ := d.climb pt deep lt low before (by omega)
      exact d.no_place placed
    exact make 16 (.inr ⟨rfl,deep⟩) (by simp only [beginAt,if_pos rfl]; omega)
  have pos : 0 < Z := by
    by_cases zero : Z=0
    · rw [zero] at deep; exact (deep (Nat.dvd_zero _)).elim
    omega
  obtain ⟨k,ord,e⟩ := Exact.of_dvd base pos (k:=3) align
  have short : k < 16 := Nat.lt_of_not_ge
    (fun h => deep (Nat.dvd_trans (Nat.pow_dvd_pow _ h) e.dvd))
  exact make k (.inl ⟨ord,short,e⟩) (by rw [beginAt,if_neg (by omega : k ≠ 16)]; omega)

theorem Data.short_live (d : Data J) (room : Q J.b < P)
    (step : ∀ t, u ≤ t → t < P → 0 ≤ x t →
      x (t+1) = Chart.positive J.b J.a t (x t).toNat)
    (first : ↑(4*J.b*V J.b : Nat) ≤ x u)
    (l : u ≤ t) (top : t ≤ V J.b) : 0 ≤ x t := by
  have hb := d.base
  have cost := d.price
  have small := (halves hb).2.2.1
  have bound (j) (low : u ≤ j) (high : j ≤ V J.b) :
      ↑(4*J.b*V J.b : Nat) ≤ x j+↑(4*J.b*j : Nat) := by
    induction j with
    | zero => rw [show 0=u by omega]; omega
    | succ j ih =>
      by_cases start : j+1=u
      · rw [start]; omega
      have last := ih (by omega) (by omega)
      have tall := Nat.mul_le_mul_left (4*J.b) (by omega : j ≤ V J.b)
      have move := step j (by omega) (by omega) (by omega)
      have := digits_power_bound (by omega : 2 ≤ J.b) (k:=3)
        (by change j < Q J.b; omega : j < J.b^3)
      rw [Chart.positive] at move
      rw [Nat.mul_succ]
      omega
  have := bound t l top
  have := Nat.mul_le_mul_left (4*J.b) top
  omega

theorem Data.byClock (d : Data J) (time : V J.b+1 ≤ I) :
    ExitEval.ByClock J.b J.a J.labels I := by
  let M := I+2*Q J.b+4*J.b*V J.b
  refine ⟨M,16+I+Q J.b,?_⟩
  rintro h large u x early pos first ⟨p,⟨i,group,rfl⟩,normal⟩ below step
  have hb := d.base
  have enough := pow_grows (by omega : 2 ≤ J.b) h
  have room : u+Q J.b < J.b^h := by omega
  apply Classical.byContradiction
  intro no
  have live (t : Nat) (l : u ≤ t) (high : t < V J.b) (ge : 0 ≤ x t) : 0 ≤ x (t+1) := by
    by_cases small : x u < M
    · exact Int.le_of_not_gt (fun neg => no ⟨small,t,l,by omega,ge,neg⟩)
    exact d.short_live (by omega) step (by unfold M at *; omega) (by omega) high
  have run : Path J (J.b^h) u i x :=
    ⟨d,group,Nat.pow_dvd_pow _ (by omega),below,step,live⟩
  exact run.contradiction ⟨Nat.le_refl _,by omega,pos,normal⟩ room (by unfold M at *; omega)

end Classification.General.Center

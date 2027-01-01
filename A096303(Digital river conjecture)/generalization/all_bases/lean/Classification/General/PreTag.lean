import Classification.General.PreTagCollision
import Classification.General.PreTagLaunch
import Classification.General.PrePresence
import Classification.General.PreWindow

/-! First-speed orbit dichotomy in the pre-hold argument.
Full coverage by zero leads gives the first inverse list. Otherwise
there is one mark per tag, including a miss or a positive lead. -/
namespace Classification.General.PreTag
open PreTerminal Matched LinePortion

variable {R₀ : Nat}
variable {r : Obstruction.Row} {i a L U h N : Nat} {d : Int}
    {P : Mark → Prop}

theorem Fixed.single (fixed : Fixed r.b a (Group r i) L U N P)
    (hr : Tower r R₀) (missing : ¬ Full r i a P) :
    Single r.b a P :=
  fixed.single_of_missing hr (fixed.thin hr) missing

/-- The second branch retains all the links for further use.
No assumption that the passage fails is needed for this alternative. -/
theorem dichotomy (hr : Tower r R₀)
    (line : Realizes r.b a 1 (Group r i))
    (all : ∀ k ≥ h, Stage r.b a d (Group r i) L U k) :
    Physical.Pre.LastList r i a ∨
    ∃ N ≥ h, ∃ P, Fixed r.b a (Group r i) L U N P ∧ Single r.b a P ∧
      (∃ c, P c ∧ ¬ Zero c) ∧ ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c := by
  by_cases good : ∀ p, PreTail.prev r i p → PreTail.Frequent r a p
  · exact Or.inl good
  obtain ⟨N,large,P,fixed⟩ := freeze all
  obtain ⟨x,px⟩ := records_from_line line all N large
  have existsMark : ∃ c, P c := ⟨x,(fixed.same N (Nat.le_refl _) x).mpr px⟩
  obtain ⟨absent,other⟩ := fixed.failed hr all existsMark good
  exact Or.inr ⟨N,large,P,fixed,fixed.single hr absent,other,
    fun _ hj => fixed.allTags hr existsMark hj⟩

/-- Public version with the one-scale delay and stabilization
thresholds supplied internally. -/
theorem firstLine (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (span : 5*((a:Int)-d) ≤ 3*(r.b:Int)) (low : d ≤ ↑a) (cost : 1 ≤ a)
    (price : a ≤ r.b) (peak : LinearPeak r.b d L (Group r i))
    (line : Realizes r.b a 1 (Group r i))
    (fast : ∀ c, Realizes r.b c 1 (Group r i) → ↑a ≤ c) :
    Physical.Pre.LastList r i a ∨
    ∃ U N P, (∀ k ≥ N, Stage r.b a d (Group r i) L U k) ∧
      Fixed r.b a (Group r i) L U N P ∧ Single r.b a P ∧
      (∃ c, P c ∧ ¬ Zero c) ∧ ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c := by
  have rot := fun k hk => rotates_group hr (r:=k) hk i
  have high : (a:Int) ≤ ↑r.b := by omega
  have top := (Obstruction.row_radix hr).2.1
  have delay : Delay r.b a (Group r i) := PreDelay.bound hb top span high rot peak fast
  obtain ⟨U,h,all⟩ := stages hb (by omega) low (by omega) high rot peak fast delay
  rcases dichotomy (checked hr) line all with done | ⟨N,large,P,rest⟩
  · exact Or.inl done
  exact Or.inr ⟨U,N,P,fun k hk => all k (by omega),rest⟩

end Classification.General.PreTag

import Classification.Seven.Approach
import Classification.Seven.Exit
import Classification.Seven.Hold
import Classification.Seven.Last

namespace Classification.Seven

/-- The two residues alternate, so correcting for the parity of
    the clock recovers the phase at every odd clock. -/
private def oddPhase (i x : Nat) :=
  if i%2=0 then 6-phase 1 0 i x else phase 1 0 i x

private theorem unchanged {i x j y : Nat} (tag : Tagged 1 0 i x)
    (p : Track 1 0 i x j y) : oddPhase i x=oddPhase j y := by
  induction p with
  | start => rfl
  | @step t v z past _ e ih =>
    rw [ih]
    have h := past.tagged tag
    unfold Tagged at h
    unfold oddPhase
    rw [e]
    split <;> split <;> omega

private theorem attach {P i x I v j y : Nat} (p : Path 1 i x I v)
    (safe : ∀ t z, Path 1 i x t z → t≤I → z<P)
    (tail : Below 1 P I v j y) : Below 1 P i x j y := by
  induction p with
  | refl => exact tail
  | step eq rest ih =>
    exact .step (safe _ _ (.refl _ _) (by have := rest.order;omega)) eq
      (ih (fun t z path => safe _ _ (.step eq path)) tail)

/-- Exact first passage at the power of seven, with both alternatives
    stated using the phase of the original checkpoint. -/
theorem passage {h i x : Nat} (law : Large) (hh : 8≤h) (early : i≤7^(h-1))
    (small : x<7^(h-4)) (start : i≤x) (tag : Tagged 1 0 i x) :
    (phase 1 0 i x=(if i%2=0 then 4 else 2) ∧ Below 1 (7^h) i x (7^h-228) (7^h+4)) ∨
    (phase 1 0 i x=(if i%2=0 then 2 else 4) ∧ Below 1 (7^h) i x (7^h-186) (7^h+8)) := by
  have cap {j y} (p : Track 1 0 i x j y) (lim : j+686≤7^h) :=
    approach law hh early small tag p lim
  let I := 7^h-686
  have big : 343≤7^(h-1) := R.pow_mono (by omega : 3≤h-1)
  have scale : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have eq : I+686=7^h := by unfold I;omega
  have align : 49 ∣ I :=
    Nat.dvd_sub (Nat.pow_dvd_pow 7 (by omega : 2≤h)) (by decide : 49 ∣ 686)
  have safe (t z : Nat) (p : Path 1 i x t z) (ht : t≤I) : z<7^h :=
    (cap (fromPath p) (by omega)).1
  obtain ⟨j,y,time,top,p⟩ := Seven.exit (.inl rfl) tag align (by omega) (by omega)
  have near : I≤j+343 := by
    by_cases ok : I≤j+343
    · exact ok
    have := (cap (fromPath p) (by omega)).2.1 (by omega)
    omega
  obtain ⟨v,low,q⟩ := hold (by omega) eq time near top
    (fun t z r ht => by rw [eq];exact safe t z (p.trans r) ht)
  have path := p.trans q
  have bound := (cap (fromPath path) (Nat.le_of_eq eq)).2.2 eq
  have odd : I%2≠0 := by have := power h;omega
  have label := unchanged tag (fromPath path)
  unfold oddPhase at label
  rw [if_neg odd] at label
  rcases last (by omega) eq low (by omega) (path.tag tag) with ⟨a,r⟩|⟨a,r⟩
  · exact .inl ⟨by split at label <;> split <;> omega,attach path safe r⟩
  exact .inr ⟨by split at label <;> split <;> omega,attach path safe r⟩

end Classification.Seven

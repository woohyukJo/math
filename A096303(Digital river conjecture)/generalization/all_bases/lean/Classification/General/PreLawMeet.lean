import Classification.General.PreLawRare
import Classification.General.PreNearby

/-! At any fixed clock all nearby starts in the same residue merge, outside an arbitrarily small exceptional fraction. Both the time and the cutoff may depend on that fraction. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

theorem near_dvd {v w : Nat} (near : Near b k v w) : b-1 ∣ ((w:Int)-v).natAbs := by
  have mod : (↑(b-1:Nat):Int) ∣ (w:Int)-v := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,near.2.2]
  obtain ⟨c,eq⟩ := mod
  exact ⟨c.natAbs,by rw [eq,Int.natAbs_mul];rfl⟩

theorem meet_law (hb : 2 ≤ b) (A : Int) (s : Nat) : MeetLaw b A s := by
  intro K k pos
  let n := 2*K+1
  let J := 2^n*(2*k)
  let L := 2*J*(K+6)
  obtain ⟨e,deep⟩ := choose_depth hb L
  let B := b^e
  let H := B*L
  let G := fun (i v : Nat) => b-1 ∣ ((i:Int)-K).natAbs ∧
    failed b B ((i:Int)-K) (sample b B A H s v) ≠ 0
  have each (i : Nat) (hi : i < n) : Rare b J (G i) := by
    by_cases dvd : b-1 ∣ ((i:Int)-K).natAbs
    · exact (rare_failure hb A s e L deep _ dvd (k:=J)
        (Nat.mul_le_mul_left _ (by unfold n at hi;omega))).weaken (Nat.le_refl _) (fun _ bad => bad.2)
    exact ⟨0,fun _ _ _ _ _ => ⟨[],by simp,fun _ _ _ h => (dvd h.1).elim⟩⟩
  let R := H*(A.natAbs+(s+H))
  have all := rare_many (n:=n) (k:=2*k) each
  have start : Rare b (2*k) (fun v => v<R+K) :=
    PreUnitLift.bounded b (R+K) (2*k) (by omega)
  refine ⟨H,(start.add all).weaken (Nat.le_refl _) ?_⟩
  intro v no
  by_cases tiny : v<R+K
  · exact Or.inl tiny
  right
  apply Classical.byContradiction
  intro empty
  apply no
  intro w near
  have low := near.1
  have top := near.2.1
  have eq : (↑(w+K-v:Nat):Int)-K=(w:Int)-v := by omega
  apply sound (e:=e) hb (by change R ≤ v;omega) (by change R ≤ w;omega)
  apply Classical.byContradiction
  intro bad
  exact empty ⟨w+K-v,by unfold n;omega,by unfold G;rw [eq];exact ⟨near_dvd near,bad⟩⟩

theorem from_net (hb : 2 ≤ b) {a p : Int} {m s C : Nat} (hm : m < b)
    (images : Net b a p m s C) :
    ∃ U, HeightRows.Negligible b fun v => ¬ PreUnitLift.Tagged b a p m U v :=
  tagged hb hm (meet_law hb _ _) images

end Classification.General.PreNearby

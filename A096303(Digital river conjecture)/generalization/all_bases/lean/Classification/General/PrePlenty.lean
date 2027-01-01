import Classification.General.PreShifts

/-!
Only a cofinal family of inner orders is used. A single fixed
exceptional set and a bounded list of integer translations give
the release condition on that family, independently of the paths.
-/
namespace Classification.General.Physical.Pre

open HeightRows

variable {r : Obstruction.Row} {D : Requests.Data} {K : Nat}

theorem plenty (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (typical : Typical r D) (offsets : BoundedOffsets r D) (K : Nat) :
    ∃ (bad : Fin 1 → Nat → Prop) (N c : Nat), (∀ i, Negligible r.b (bad i)) ∧
      ∀ B : Nat, ∃ H ≥ B, ∀ t n X Z : Nat, r.b^t ≤ H → n < t →
        Scale.center r.b*r.b^(H-2) < X →
        X-Scale.center r.b*r.b^(H-2) < r.b^(H-2) →
        X=Z+r.b^(n-1)*r.b^n →
        ∃ moves : List (Fin 1 × Int), moves.length ≤ N ∧
          (∀ p ∈ moves, p.2.natAbs ≤ r.b^(H+c)) ∧
          ∀ h ∈ interval (r.b-1) (r.b^n) (r.b^n/K) Z,
            SafeAt (r.b-1) bad moves h → Release r D h := by
  obtain ⟨U,thin⟩ := typical
  obtain ⟨N,c,L,translations⟩ := offsets
  obtain ⟨J,gap⟩ := shift_bound hb U c
  obtain ⟨M,small⟩ := Scale.small hb
  refine ⟨fun _ v => ¬GoodStart r D U v,N,c,fun _ => thin,?_⟩
  intro B
  obtain ⟨l,hl,H,hH,good⟩ := Scale.cofinal hb (B+9+M+J+L)
  obtain ⟨moves,count,bound,cover⟩ := translations l H (by omega) (by omega) good
  obtain ⟨size,fit⟩ := small H (by omega)
  refine ⟨H,by omega,?_⟩
  intro t n X Z digit order start stop cell
  refine ⟨shiftList moves,by simpa only [shiftList,List.length_map] using count,?_,?_⟩
  · intro p hp
    obtain ⟨δ,hδ,rfl⟩ := List.mem_map.mp hp
    exact bound _ hδ
  intro h inside safe
  have strip := Scale.strip hb size fit digit order start stop cell inside
  have := strip.after
  exact shifted_release (List.of_mem_zip mem).1 (Requests.record_covered mem)
    (by omega) (cover h strip) safe (fun δ passed =>
      gap H h (by omega) strip δ (bound _ passed))

end Classification.General.Physical.Pre

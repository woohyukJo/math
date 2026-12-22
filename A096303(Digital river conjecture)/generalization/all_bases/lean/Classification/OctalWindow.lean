import Classification.OctalRun

namespace Classification.Octal.Window
variable {p : Data} {s : Scale p} {u : Nat}

attribute [local irreducible] run
theorem checkedMarks {r : Nat} (room : 12288≤8^s.h) (ok : batch p.a=true)
    (hr : r<106) (ph : phase p.a r=true)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (point s.h 0 (4095-r))) :
    Marks s u := by
  simp only [batch,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨f,g⟩,j⟩,k⟩ := ok
  have initial := f r hr
  rw [ph] at initial
  have start : run p.a (arrives 64 (at64 p.a)) 64 0 (4095-r)=true := by
    simpa only [Bool.not_true,Bool.false_or] using initial
  obtain ⟨v,hv,a⟩ := segment room (by decide) start hit
  obtain ⟨w,hw,b⟩ := segment room (by decide) (g v hv) a
  obtain ⟨z,hz,c⟩ := segment room (by decide) (j w hw) b
  obtain ⟨i,x,t,d⟩ := runSound room (by decide) (k z hz) c
  exact endpointSound room t d

theorem fromDeficit {r c : Nat}
    (base : p=first ∧ c=3 ∨ p=second ∧ c=1)
    (entry : Entry s c 0 u) (hr : r<106)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (deficit s.h r)) :
    Marks s u := by
  have room : 12288≤8^s.h := by have := s.room;omega
  have lab : octLabel ((deficit s.h r+Clock.drift O s.h p.a)%7)=c := by
    obtain ⟨j,eq⟩ := hit
    rw [← eq,← Gate.termIter,table8.invariant (by decide : 2≤O.b) (by decide)
        (by decide : 7 ∣ O.b-1)]
    exact entry.2.1
  rw [residueDeficit s.fits room] at lab
  rw [← deficitPoint room hr] at hit
  apply checkedMarks room _ hr _ hit
  · rcases base with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact firstChecked
    exact secondChecked
  rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [first,phase,octLabel,if_true,Bool.or_eq_true,beq_iff_eq] at lab ⊢
    split at lab <;> first | omega | (split at lab <;> omega)
  simp only [second,phase,octLabel,show ¬(2:Nat)=1 by decide,if_false,Bool.or_eq_true,beq_iff_eq] at lab ⊢
  split at lab <;> first | omega | (split at lab <;> omega)

end Classification.Octal.Window

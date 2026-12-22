import Classification.Lag.Jumps

namespace Classification.Octal.Lag
open Envelope

variable {X T H Y U W Z F G i x : Nat}

/-- The initial height fits the absolute threshold, even if its clock
    is late. Only a path already present at the cut may use credit H. -/
def Mark (i x X T H : Nat) := x≤4096*X ∧
  ∀ y, Track 3 0 i x (T*64) y → y≤4096*X+H

theorem advance (lt : X<Y) (lim : Y<4096) (time : T≤Z) (stop : Z≤U)
    (hi : U<32768) (cap : H<4096) (cost : Pay X T H Y Z)
    (words : trail Y W (U-Z) Z 64=true)
    (tag : Tagged 2 3 0 i x) (mark : Mark i x X T H) :
    Mark i x Y U W := by
  have sx := mark.1
  refine ⟨by omega,?_⟩
  intro y p
  have short : Z<32768 := by omega
  rw [← Nat.add_sub_of_le stop] at p
  by_cases late : Z*64≤i
  · exact along lim (by omega : Z+(U-Z)<32768) (by decide : 64≤64) words late (.inl (by omega)) tag p
  obtain ⟨z,l,r⟩ := p.cutAt (by omega : i≤Z*64) (by omega)
  have small : z<4096*Y := by
    by_cases fresh : T*64≤i
    · exact paid lt lim time short cost cap fresh (Nat.le_refl _) (by omega) (.inr sx) tag l
    obtain ⟨v,t,b⟩ := l.cutAt (by omega : i≤T*64) (by omega)
    exact paid lt lim time short cost cap (Nat.le_refl _) (Nat.le_refl _) (mark.2 _ t)
      (.inl (Nat.dvd_mul_left _ _)) (t.tagged tag) b
  exact along lim (by omega : Z+(U-Z)<32768) (by decide : 64≤64) words
    (Nat.le_refl _) (.inl (by omega)) (l.tagged tag) r

theorem travel {rows : Jumps} (test : jumps F G X T H rows=true)
    (tag : Tagged 2 3 0 i x) (mark : Mark i x X T H) :
    ∃ h, h<4096 ∧ Mark i x F G h := by
  induction rows generalizing X T H with
  | nil =>
    simp only [jumps,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    rw [← test.1.1,← test.1.2]
    exact ⟨H,test.2,mark⟩
  | cons row rest ih =>
    obtain ⟨Y,U,Z,W⟩ := row
    simp only [jumps,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨lt,lim⟩,a⟩,b⟩,c⟩,cap⟩,cost⟩,words⟩,tail⟩ := test
    exact ih tail (advance lt lim a b c cap cost words tag mark)

theorem finish {m : Nat} {rows : Jumps} (test : jumps F G X 0 64 rows=true)
    (scale : 7*8^m=4096*X) (time : 7*8^m=G*64) (space : 4096*(F+1)≤56*8^m) :
    ShortPeak m := by
  intro i x y small tag path
  have mark : Mark i x X 0 64 := by
    refine ⟨by omega,?_⟩
    intro z p
    have := p.time
    rw [p.same (by omega)];omega
  obtain ⟨h,lim,q⟩ := travel test tag mark
  have r := fromPath path
  rw [time] at r
  have := q.2 _ r
  omega

theorem five : ShortPeak 5 := finish pathFive (by decide) (by decide) (by decide)
theorem six : ShortPeak 6 := finish pathSix (by decide) (by decide) (by decide)

end Classification.Octal.Lag

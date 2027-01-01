import Classification.General.WordLoss

/-! An interruption of the lower comparison ends strictly before
the final cut. The bound is nonpositive relative to the pivot at
every possible recovery clock. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {r : Obstruction.Row} {z i t h η s I : Nat}
    {p : Int} {x f : Nat → Int}

/-- The only property needed of the high-order recovery estimates. -/
def Repair (J : Job) (η : Nat) (p : Int) : Prop :=
  ∀ {k W t : Nat} {x : Nat → Int},
    J.h+2 ≤ k → J.b^k ∣ W → ¬J.b^(k+1) ∣ W →
    t < W → W ≤ t+((J.b-1)*k+J.allowance) →
    0 ≤ x t → (W:Int) ≤ x t+η → x t+η < (W:Int)+↑(J.b^k : Nat) →
    x (t+1)+η < (W:Int) →
    Chart.Normal J.b (J.a+η) ⟨t,x t⟩ p →
    (∀ j, t ≤ j → j < W+J.delay → 0 ≤ x j →
      x (j+1) = Chart.positive J.b (J.a+η) j (x j).toNat) →
    ∃ u, W ≤ u ∧ u ≤ W+J.delay ∧ (W:Int) ≤ x u+η ∧ ∀ j, t ≤ j → j ≤ u → 0 ≤ x j

theorem of_law (eq : J.b=r.b) (shift : η < J.b)
    (law : Recover.Law r J.a J.allowance J.delay (J.h+2)) (i : Nat) :
    Repair J η ↑(2^i*r.x : Nat) := by
  unfold Repair
  rw [eq] at shift ⊢
  intro k W t x high div exactK lo hi
  exact law high div exactK lo hi shift

theorem repair (mem : J ∈ roster) (deep : 4 ≤ h) (cut : s+J.b^3=J.b^h)
    (shift : η < J.b) (law : Repair J η p)
    (steps : ∀ j, t ≤ j → j < s → 0 ≤ x j →
      x (j+1) = Chart.positive J.b (J.a+η) j (x j).toNat)
    (path : ∀ j, j < s → Edge J j (f j) (f (j+1)))
    (label : Chart.Normal J.b J.a ⟨t,f t⟩ p)
    (norm : Chart.Normal J.b (J.a+η) ⟨t,x t⟩ p)
    (time : t < s) (pos : 0 ≤ x t) (small : x t < ↑(J.b^h : Nat))
    (attached : f t ≤ x t+η) (miss : x (t+1)+η < f (t+1)) :
    ∃ u, t < u ∧ u < s ∧ f u ≤ x u+η ∧ ∀ j, t ≤ j → j ≤ u → 0 ≤ x j := by
  have move := steps t (Nat.le_refl _) time pos
  have edge := path t time
  have hb := base mem
  have hb2 : 2 ≤ J.b := by omega
  have lost := loss hb2 (positive_next hb2 norm pos move) (edge.normal mem label) miss
  obtain ⟨U,div,lo,hi,ahead,cap,clock⟩ := edge.lost mem label norm pos move attached miss
  obtain ⟨k,W,large,aligned,exactK,left,right,above,near,fall,room⟩ :=
    next_pivot mem deep (by omega : t < J.b^h) shift pos small move div lo hi ahead cap clock lost
  obtain ⟨u,le,early,got,inside⟩ := law large aligned exactK left right pos above near fall norm
    (fun j l h => steps j l (by omega))
  have high := (setup mem).2.2.1
  have depth : 4 ≤ k := by omega
  have resume := (path u (by omega)).reset (Nat.dvd_trans (Nat.pow_dvd_pow _ depth) aligned)
    le early (Nat.lt_trans (setup mem).2.2.2.2.2.2.2.2.2 (by
      rw [← width J]
      have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < J.b)
        (Nat.pow_pos (n:=3) (by omega : 0 < J.b))
      rwa [Nat.one_mul] at this))
  exact ⟨u,by omega,by omega,Int.le_trans resume got,inside⟩

end Classification.General.LowerWord

import Classification.General.PreOuterWord

/-! A single complementary estimate controls the deficit after the reset and after the next full crossing. -/
namespace Classification.General.Physical.Pre.Outer
open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}

theorem Word.ordinary (word : Word b H L A allow x) (stop : t ≤ b^H)
    (under : ∀ k, s ≤ k → k < t → x k < pivotHeight b H) :
    ExactPortion b A s t x := by
  intro k l u
  simp only [word.step k (by omega),update,if_pos (under k l u)]

theorem retain (hb : 128 ≤ b) (floor : -↑b ≤ A) (start : s ≤ t) (stop : t ≤ b^H)
    (run : ExactPortion b A s t x)
    (size : (b-1)*H+b ≤ K) (init : b^H ≤ x s+K)
    (rev : Reverse.Bounded b b K N) : b^H ≤ x t+N := by
  have base : 2 ≤ b := by omega
  have go (w : Nat) (l : s ≤ w) (u : w ≤ t) :
      Reverse.Reach b b K (b^H-w) (b^H-1-x w) := by
    induction w with
    | zero =>
      rw [show 0=s by omega]
      exact Reverse.Reach.start (by omega)
    | succ w ih =>
      by_cases eq : w+1=s
      · rw [eq]
        exact Reverse.Reach.start (by omega)
      have prev := ih (by omega) (by omega)
      rw [show b^H-w=b^H-(w+1)+1 by omega] at prev
      apply prev.step
      have act := run w (by omega) u
      unfold Chart.positive at act
      have clock := digits_complement base H w (by omega)
      rw [show b^H-1-w=b^H-(w+1) by omega] at clock
      by_cases below : x w < b^H
      · have level := digits_complement base H _ below
        omega
      omega
  have := (go t start (Nat.le_refl _)).bound rev
  omega

structure Cost (b H : Nat) : Prop where
  base : 128 ≤ b
  positive : 10 ≤ H
  size : 4000*b ≤ H
  margin : 1000*(2^b*((b-1)*H+b)) ≤ b^(H-1)
  tight : Reverse.Bounded b b ((b-1)*H+b) ((b-1)*H+H/1000)
  bound : ∀ F ≥ (b-1)*H+b, Reverse.Bounded b b F (F+F/100)

theorem costs (hb : 128 ≤ b) :
    ∃ N, ∀ H ≥ N, Cost b H := by
  have base : 2 ≤ b := by omega
  obtain ⟨S,small⟩ := Reverse.relative_bound base (b:Int) (by omega : 0 < 4000*b)
  obtain ⟨T,large⟩ := Reverse.relative_bound base (b:Int) (by decide : 0 < 100)
  let M := 1000*2^b
  obtain ⟨R,big⟩ := affine_pow base (M*(b-1)) (M*((b-1)+b))
  refine ⟨S+T+4000*b+R+10,?_⟩
  intro H hi
  have pos := Nat.le_mul_of_pos_left H (by omega : 0 < b-1)
  refine ⟨hb,by omega,by omega,?_,?_,fun F le => large _ (by omega)⟩
  · have := big (H-1) (by omega)
    rw [← Nat.mul_assoc 1000]
    change M*((b-1)*H+b) ≤ b^(H-1)
    rw [show (b-1)*H+b=(b-1)*(H-1)+((b-1)+b) by
      rw [← Nat.add_assoc,← Nat.mul_succ,show (H-1).succ=H by omega],Nat.mul_add,← Nat.mul_assoc]
    exact Nat.le_of_lt this
  apply Reverse.Bounded.weaken (small ((b-1)*H+b) (by omega)) (Int.le_refl _) (Nat.le_refl _)
  have div := Nat.mul_div_le ((b-1)*H+b) (4000*b)
  rw [Nat.mul_assoc] at div
  have top := Nat.mul_le_mul_right H (Nat.sub_le b 1)
  have cap : 4000*(((b-1)*H+b)/(4000*b)) ≤ H+1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [Nat.mul_left_comm,Nat.mul_succ]; omega
  omega

theorem Cost.room (R : Cost b H) :
    1000*((b-1)*H+b) ≤ b^(H-1) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))) R.margin

end Classification.General.Physical.Pre.Outer

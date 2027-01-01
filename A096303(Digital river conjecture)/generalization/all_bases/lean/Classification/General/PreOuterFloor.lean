import Classification.General.PreOuterWord

/-! The deficit before the last cell is controlled by the complementary clock. -/
namespace Classification.General.Physical.Pre.Outer
open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}

theorem reach (hb : 128 ≤ b) (cost : -↑b ≤ A)
    (run : Free b h A allow X T (b^h)) (init : 0 ≤ X T)
    (l : T ≤ t) (u : t < b^h) :
    Reverse.Reach b b ((b-1)*h+b) (b^h-1-t) (-1-X t).toNat := by
  induction t with
  | zero =>
    apply Reverse.Reach.start
    rw [show 0=T by omega]
    omega
  | succ t ih =>
    by_cases atT : t+1=T
    · rw [atT];exact Reverse.Reach.start (by omega)
    have last := ih (by omega) (by omega)
    have st := run.steps t (by omega) (by omega)
    by_cases pos : 0 ≤ X t
    · apply Reverse.Reach.start
      have := digits_power_bound (by omega : 2 ≤ b) (by omega : t < b^h)
      simp only [Chart.raw,if_pos pos,Chart.positive] at st
      omega
    have comp := digits_complement (by omega : 2 ≤ b) h _ u
    rw [show b^h-1-t=b^h-1-(t+1)+1 by omega] at last
    simp only [Chart.raw,if_neg pos,Chart.negative] at st
    apply last.step
    omega

theorem floor_ready (hb : 128 ≤ b) :
    ∃ N, ∀ H ≥ N, ∀ h, Scale.Strip b H h →
      H+3 ≤ h ∧ 1000*(H+2)*b ≤ b^H ∧
      ∀ A : Int, -↑b ≤ A → ∀ T X allow,
        Free b h A allow X T (b^h) → 0 ≤ X T →
        ∀ t, T ≤ t → t < b^h →
          ↑(b^H:Nat) ≤ 2*(X t+↑(pivotHeight b H:Nat)) := by
  have base : 2 ≤ b := by omega
  obtain ⟨L,rev⟩ := Reverse.relative_bound base (b:Int) (show 0 < 100*b by omega)
  obtain ⟨B,big⟩ := affine_pow base (1000*b) (2000*b)
  refine ⟨L+B+10,?_⟩
  intro H hH h strip
  have size : 1000*(H+2)*b ≤ b^H := by
    have := big H (by omega)
    rw [Nat.mul_right_comm,Nat.mul_add,Nat.mul_comm (1000*b) 2]
    omega
  have bound := strip.after
  have mono := Nat.pow_le_pow_right (show 0 < b by omega) (Nat.sub_le H 1)
  have tight := Nat.mul_le_mul_right (b^(H-1)) hb
  rw [← Nat.pow_succ',show (H-1).succ=H by omega] at tight
  have bot := strip.lower
  have up := strip.upper
  have eq := strip.balance
  unfold Scale.level at eq
  have order := Nat.mul_le_mul_right H (Nat.sub_le b 1)
  have short := Nat.mul_le_mul_right (b^H) (Nat.sub_le b 4)
  have weight := strip.weight hb
  have eqH : b*H+2*b=(H+2)*b := by rw [Nat.add_mul,Nat.mul_comm b]
  rw [Nat.mul_assoc 1000] at size
  have budget : 1000*(b*H+2*b) ≤ b^H := by rwa [eqH]
  have deep : H+3 ≤ h := by
    by_cases small : h ≤ H+2
    · have bad := Nat.mul_le_mul (Nat.sub_le b 1) small
      rw [Nat.mul_add,Nat.mul_two] at bad
      omega
    omega
  refine ⟨deep,by rwa [Nat.mul_assoc],?_⟩
  have d := Nat.le_mul_of_pos_left h (by omega : 0 < b-1)
  have limit : Reverse.Bounded b b ((b-1)*h+b) (((b-1)*h+b)+((b-1)*h+b)/(100*b)) := rev ((b-1)*h+b) (by omega)
  have loss : 50*(((b-1)*h+b)/(100*b)) ≤ b^H := by
    have temp := Nat.mul_div_le ((b-1)*h+b) (100*b)
    rw [Nat.mul_assoc 100] at temp
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [Nat.mul_left_comm]
    omega
  intro A cost T X allow run init t l u
  have := (reach hb cost run init l u).bound limit
  unfold pivotHeight
  omega

end Classification.General.Physical.Pre.Outer

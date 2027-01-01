import Classification.General.PreTrackHeld
import Classification.General.WordPivot

/-! On a fall choose the first new aligned level after the present
clock at the highest differing digit of t and floor(x(t)/b). -/
namespace Classification.General.PreTrack

structure Waiting (b n t C d : Nat) (x : Nat → Int) : Prop where
  pos : 0 < C
  deep : (meshExtra b+23) ≤ d
  aligned : b^d ∣ C
  time : t ≤ C
  inside : C ≤ t+b^d
  stop : C ≤ b^n
  last : C=b^n → d=(meshExtra b+23)
  near : deficit b C x t ≤ floor b (d+1)

variable {b g a n m C d t z : Nat} {p : Int} {x : Nat → Int}

private theorem highest (hb : 2 ≤ b) (deep : d ≤ n)
    (start : t/b^d < z/b^d) (same : t/b^n=z/b^n) (le : t ≤ z) :
    ∃ k, d ≤ k ∧ t/b^k < z/b^k ∧ t/b^(k+1)=z/b^(k+1) := by
  induction n with
  | zero =>
    have : d=0 := by omega
    rw [this] at start
    omega
  | succ n ih =>
    have pos : 0 < b^n := Nat.pow_pos (by omega)
    have order : t/b^n ≤ z/b^n :=
      (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) le)
    have lt : d ≤ n := by
      by_cases eq : d=n+1
      · rw [eq] at start
        omega
      omega
    by_cases eq : t/b^n=z/b^n
    · exact ih lt eq
    exact ⟨n,lt,by omega,same⟩

theorem pivot (hb : 2 ≤ b) (div : b^d ∣ C) (lt : t < C) (near : C ≤ t+b^d)
    (space : C ≤ z) (top : z < b^n) :
    ∃ k Y, d ≤ k ∧ C ≤ Y ∧ Y ≤ z ∧ b^k ∣ Y ∧ Y ≤ t+b^k ∧
      digits b t+1 ≤ digits b z+(b-1)*k := by
  have deep : d ≤ n := by
    have lower := Nat.le_of_dvd (by omega : 0 < C) div
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_lt bad)
    omega
  have start : t/b^d < z/b^d := by
    obtain ⟨u,eq⟩ := div
    rw [Nat.mul_comm] at eq
    have pos : 0 < b^d := Nat.pow_pos (by omega)
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).mpr (by omega : t < u*b^d))
      ((Nat.le_div_iff_mul_le pos).mpr (by omega))
  have same : t/b^n=z/b^n := by rw [Nat.div_eq_of_lt (by omega : t<b^n),Nat.div_eq_of_lt top]
  obtain ⟨k,lk,gap,eq⟩ := highest hb deep start same (by omega)
  have pk := Nat.pow_pos (n:=k) (by omega : 0 < b)
  let Y := (t/b^k+1)*b^k
  have upper : Y ≤ z := (Nat.le_div_iff_mul_le pk).mp gap
  have dy : b^k ∣ Y := Nat.dvd_mul_left _ _
  have below : t < Y := (Nat.div_lt_iff_lt_mul pk).mp (Nat.lt_succ_self _)
  have within : Y ≤ t+b^k := by
    rw [show Y=t/b^k*b^k+b^k from Nat.succ_mul _ _]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have aligned := Nat.dvd_trans (Nat.pow_dvd_pow b lk) dy
  have order : C ≤ Y := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.le_of_dvd (by omega : 0 < C-Y) (Nat.dvd_sub div aligned)
    omega
  exact ⟨k,Y,lk,order,upper,dy,within,(LowerWord.differ hb gap eq).2⟩

theorem Mission.fall (run : Mission b g a n m p x) (watch : Waiting b n t C d x)
    {s : Nat} (left : t ≤ s) (right : s < C)
    (above : ↑(b*C:Nat) ≤ x s) :
    ∃ k Y, C ≤ Y ∧ Waiting b n (s+1) Y k x := by
  have hb := run.price.hb
  have due := watch.stop
  have pos : 0 < b := by omega
  have place : C ≤ (x s).toNat/b :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  have under : (x s).toNat/b < b^n := by
    rw [Nat.div_lt_iff_lt_mul pos,← Nat.pow_succ,Nat.succ_eq_add_one]
    have := run.miss s (by omega)
    have := Nat.pow_pos (n:=n+1) pos
    omega
  have inside := watch.inside
  obtain ⟨k,Y,depth,low,le,dv,room,cost⟩ := pivot hb watch.aligned right (by omega) place under
  have space : b*Y ≤ (x s).toNat := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp le
  have step := run.steps s (by omega) (by omega)
  rw [PreNext.step,if_pos (by omega),Chart.positive,digits_eq hb (x s).toNat] at step
  have deep := watch.deep
  refine ⟨k,Y,low,by omega,by omega,dv,by omega,by omega,by omega,by intro; omega,?_⟩
  have := Nat.mul_le_mul_left (b-1) (by omega : k ≤ k+1)
  unfold deficit floor
  omega

end Classification.General.PreTrack

import Classification.General.PreWrapGuard

/-! Allow a price of up to two full digit sums. The last count then needs six good phases, so we shorten each of the two search intervals. -/
namespace Classification.General.PreFast.Strict
open PreInner Barrier Reverse
variable {b B i q n t h j r s T : Nat} {x : Nat → Int} {A p L y z : Int}

theorem good (hb : 128 ≤ b) (st : Projection.StableNonzero b p) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s+2*(b/14) ∧ Good b (tag b p t) := by
  have hb' : 2 ≤ b := by omega
  have big := Reverse.power_affine (by decide : 2 ≤ 2) (a := 14) (c := 14) (k := 9)
    (by decide) (by decide) (by omega : 9 ≤ b/14)
  have size : b-1 ≤ 2^(b/14) := by omega
  obtain ⟨u,hu,hu',hi⟩ := reaches_high hb' st size s
  obtain ⟨t,ht,ht',ok⟩ := reaches_good hb' st size hi
  exact ⟨t,by omega,by omega,ok⟩


theorem increment (hb : 128 ≤ b) (ha : 3*↑(b-1 : Nat)+16 < 4*A)
    (hd : b ∣ T) (low : T+4 < t+b) (high : t < T)
    (pos : 0 ≤ z) (small : z < ↑(b*T : Nat)) (bar : -4*↑(b-1 : Nat) ≤ excess b A t z)
    (cap : A ≤ 2*↑(b-1 : Nat)) (st : Projection.StableNonzero b p)
    (hp : Chart.Normal b A ⟨t,z⟩ p)
    (step : y = Chart.positive b A t z.toNat)
    (mult : (↑(b-1 : Nat) : Int) ∣ L) (le : L ≤ excess b A t z) :
    L ≤ excess b A (t+1) y ∧ (Good b (tag b p t) → L+↑(b-1 : Nat) ≤ excess b A (t+1) y) := by
  have hb' : 2 ≤ b := by omega
  let q := z.toNat/b
  let r := z.toNat%b
  have decomp : b*q+r = z.toNat := Nat.div_add_mod _ _
  have rem : r < b := Nat.mod_lt _ (by omega)
  have upper : q < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    omega
  have lower : T ≤ q+b := by
    have h : t ≤ q+5 := by
      apply Nat.le_of_not_gt
      intro far
      have := Nat.mul_le_mul_left b (by omega : q+6 ≤ t)
      rw [Nat.mul_add,Nat.mul_comm _ 6] at this
      unfold excess at bar
      omega
    omega
  have cost := same_block hb' hd (by omega : T ≤ t+b) high lower upper
  have repr : excess b A t z =
      ((↑(b-1 : Nat) : Int)+1)*((q : Int)-t)+r-((b : Int)-A) := by
    rw [excess, show (↑(b-1 : Nat) : Int)+1 = ↑b by omega,Int.mul_sub,
        ← Int.ofNat_mul, ← Int.ofNat_mul]
    omega
  obtain ⟨lo,hi⟩ := tag_bounds hb' st t
  have out := count_step (by omega) (by omega) (Int.le_of_lt lo) hi
    (excess_tag hb' hp) (Int.ofNat_nonneg r) repr bar mult le
  rw [Chart.positive,digits_eq hb' z.toNat] at step
  change y = ↑z.toNat + ↑(digits b q+r) + A - digits b t at step
  have next : excess b A (t+1) y = excess b A t z+r+((q : Int)-t)-((b : Int)-A) := by
    rw [excess,excess,Nat.mul_succ]
    omega
  rw [next]
  exact out


structure Range (b : Nat) (A : Int) : Prop where
  base : 128≤b
  price : 3*↑(b-1:Nat)+16<4*A
  upper : A≤2*↑(b-1:Nat)

structure Below (b n q : Nat) (A p : Int) (x : Nat → Int) : Prop where
  positive : 1≤q
  digit : q<b
  order : 3≤n
  stable : Projection.StableNonzero b p
  initial : 0≤x 0
  short : ∀ j<q*b^(n-1), x j<↑(q*b^n:Nat)
  phase : ∀ j<q*b^(n-1), Chart.Normal b A ⟨j,x j⟩ p
  step : ∀ j≤q*b^(n-1), 0≤x j → x (j+1)=Chart.positive b A j (x j).toNat

namespace Below
variable (run : Below b n q A p x) (cost : Range b A)
include run cost

theorem safe (hi : t<q*b^(n-1)) (last : q*b^(n-1)+4<t+b) :
    -4*↑(b-1:Nat)≤excess b A t (x t) := by
  have := cost.base
  have := cost.price
  have high : margin b≤A.toNat := by unfold margin;omega
  have lower := run.initial
  have safe0 : Safe b A.toNat x 0 := by rw [Safe,Nat.mul_zero];omega
  have steps : Lower b A.toNat (q*b^n) (q*b^(n-1)) x 0 := by
    intro j _ u pos _
    rw [run.step j u pos,Chart.positive];omega
  have endpt := protected_end (by omega) high run.positive run.digit (Nat.zero_le t)
    (by omega) lower safe0 (fun j _ l => run.short j (by omega)) steps (by omega)
  unfold Safe at endpt
  unfold excess
  omega

theorem gain (time : t+1<q*b^(n-1)) (last : q*b^(n-1)+4<t+b)
    (mult : (↑(b-1:Nat):Int) ∣ L) (le : L≤excess b A t (x t)) :
    L≤excess b A (t+1) (x (t+1)) ∧
    (Good b (tag b p t) → L+↑(b-1:Nat)≤excess b A (t+1) (x (t+1))) := by
  have := run.order
  have div : b∣q*b^(n-1) := Nat.dvd_mul_left_of_dvd
    (by have x := Nat.pow_dvd_pow b (by omega : 1≤n-1);rwa [Nat.pow_one] at x) _
  have height := run.short t (by omega)
  rw [show q*b^n=b*(q*b^(n-1)) by rw [Nat.mul_left_comm b q,← Nat.pow_succ',
    show (n-1).succ=n by omega]] at height
  have bar := run.safe cost (by omega : t<q*b^(n-1)) last
  have pos : 0≤x t := by
    have hb := cost.base
    have := cost.upper
    have wide := Nat.mul_le_mul_right b (by omega : 8≤b)
    rw [← Nat.pow_two] at wide
    have len := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by omega : 2≤n-1))
      (Nat.le_mul_of_pos_left (b^(n-1)) run.positive)
    have := Nat.mul_le_mul_left b (by omega : 6≤t)
    rw [Nat.mul_comm b 6] at this
    unfold excess at bar;omega
  exact increment cost.base cost.price div last (by omega) pos height
    bar cost.upper run.stable (run.phase _ (by omega))
    (run.step _ (by omega) pos) mult le
end Below

end Classification.General.PreFast.Strict

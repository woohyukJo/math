import Classification.OctalGridWeight
namespace Classification.Octal.Grid
open Cell

variable {k x y p : Nat}

theorem edgeSmall (hk : 40≤k) : k+12≤8^(k-12) := by
  have g : 300*(k-12)+600<8^(k-12) := Reverse.growth O _ (by omega)
  omega

/-- On the trimmed copy, the gap from every earlier prefix
    exceeds its largest possible digit sum. -/
theorem copyGood (hk : 40≤k) (hp : p<8^8) (safe : 8^(k-12)≤x) (lt : x<8^k)
    (g : Good x) : Good (p*8^k+x) := by
  intro z small
  have eq : O.s (p*8^k+x)=O.s p+O.s x := O.prefixSum p k x lt
  have id : 4096*(p*8^k+x)=p*8^(4+k)+4096*x := by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_left_comm 4096 p]
  rw [eq,id]
  rw [id] at small
  by_cases low : z<p*8^(4+k)
  · have b := Nat.mul_le_mul_right (8^(4+k)) (Nat.le_of_lt hp)
    rw [← Nat.pow_add,show 8+(4+k)=k+12 by omega] at b
    have := edgeSmall hk
    have : O.s z≤7*(k+12) := O.lowDigits (k+12) z (by change z<8^(k+12);omega)
    omega
  let u := z-p*8^(4+k)
  have short : u<4096*x := by unfold u;omega
  have ul : u<8^(4+k) := by rw [Nat.pow_add];change _<4096*8^k;omega
  have h : O.s (p*8^(4+k)+u)=O.s p+O.s u := O.prefixSum p _ _ ul
  have := g u short
  rw [show z=p*8^(4+k)+u by unfold u;omega,h];omega

theorem keep (hk : 40≤k) :
    989*radixSum^k≤1000*span (mass k) (8^(k-12)) (8^k) := by
  have base := Cell.lower (show 4≤k by omega)
  have lim : total (mass k) (8^(k-12))≤total (wt k) (8^(k-12)) := by
    apply Cell.mono
    intro t _
    unfold mass;split <;> omega
  have e := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le (show 12≤k by omega)] at e
  have extra := Nat.mul_le_mul_right (radixSum^(k-12))
    (show 1000*den^12≤radixSum^12 by decide +kernel)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (show 12≤k by omega)] at extra
  unfold span;omega

theorem each (hk : 40≤k) (hp : p<8^8) :
    989*radixSum^k*wt 8 p≤1000*span (mass (8+k)) (p*8^k+8^(k-12)) ((p+1)*8^k) := by
  have le := Nat.mul_le_mul_left (wt 8 p) (keep hk)
  rw [Nat.mul_comm (wt 8 p),Nat.mul_left_comm _ 1000] at le
  rw [Nat.succ_mul p,shift]
  apply Nat.le_trans le
  apply Nat.mul_le_mul_left
  rw [← spanMul]
  apply spanMono
  intro t low high
  by_cases g : Good t
  · rw [goodMass g,goodMass (copyGood hk hp low high g),splitPrice hp high];omega
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem range (hk : 40≤k) (lt : x<y) (lim : y≤8^8) :
    989*radixSum^k*span (wt 8) x y≤
      1000*span (mass (8+k)) (x*8^k+8^(k-12)) (y*8^k) := by
  induction y with
  | zero => omega
  | succ y ih =>
    have step := each hk (show y<8^8 from lim)
    have e : span (wt 8) y (y+1)=wt 8 y := by rw [span,total];omega
    by_cases last : x=y
    · subst x;rw [e];exact step
    have t := ih (by omega) (by omega)
    have a := Nat.mul_le_mul_right (8^k) (show x+1≤y by omega)
    rw [Nat.succ_mul x] at a
    have s : 8^(k-12)≤8^k := O.pow_mono (Nat.sub_le _ _)
    have u : y*8^k≤(y+1)*8^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [join _ (show x≤y by omega) (Nat.le_succ _),e,Nat.mul_add,
      join (mass (8+k)) (show x*8^k+8^(k-12)≤y*8^k by omega) u,Nat.mul_add]
    exact Nat.add_le_add t (Nat.le_trans step (Nat.mul_le_mul_left _
      (contained _ (Nat.le_add_right _ _) (Nat.le_refl _))))

theorem priced (hk : 40≤k) (lt : x<y) (lim : y≤8^5) :
    989*radixSum^k*(den^3*span (wt 5) x y)≤
      1000*span (mass (8+k)) (x*8^k+8^(k-12)) (y*8^k) := by
  have eq (p : Nat) (hp : p≤8^5) : total (wt 8) p=den^3*total (wt 5) p :=
    constantScale (fun _ e => weightLong 3 (Nat.lt_of_lt_of_le e hp))
  have id : span (wt 8) x y=den^3*span (wt 5) x y := by
    rw [span,eq x (by omega),eq y lim,span,Nat.mul_sub]
  rw [← id]
  exact range hk lt (by omega)

end Classification.Octal.Grid

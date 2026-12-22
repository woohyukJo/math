import Classification.OctalGridMass
import Classification.Cubic.Rate

namespace Classification.Octal.Cubic
open Cell (total Good constantScale extendTotal)
open Grid (span shift spanMono spanMul join contained)

def den : Nat := 8^7
def factor (q : Nat) := 7^q*8^(7-q)
def radixSum := factor 0+factor 1+factor 2+factor 3+factor 4+factor 5+factor 6+factor 7

open Classical in
noncomputable def mass (h A : Nat) := if Cell.Good A then wt h A else 0

variable {k j n x h y p i A : Nat}

theorem goodMass (g : Cell.Good A) (h : Nat) : mass h A=wt h A := by
  unfold mass;rw [if_pos g]

theorem most (hx : x<8^k) : wt k x≤den^k := by
  have g := smaller (Nat.zero_le _) (show O.s x≤7*k from O.lowDigits k x hx)
  simpa only [wt,price,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,den,Nat.pow_mul] using g

theorem weightSplit (hj : j<8) (hx : x<8^k) :
    wt (k+1) (j*8^k+x)=factor j*wt k x := by
  have s : O.s (j*8^k+x)=O.s j+O.s x := O.prefixSum j k _ hx
  have h : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price factor
  rw [s,O.small j hj,show 7*(k+1)-(j+O.s x)=7-j+(7*k-O.s x) by omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightLong (n : Nat) (hx : x<8^k) :
    wt (n+k) x=den^n*wt k x := by
  have h : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price den
  rw [show 7*(n+k)-O.s x=7*n+(7*k-O.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,← Nat.pow_mul]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem massLong (n : Nat) (hx : x<8^k) :
    mass (n+k) x=den^n*mass k x := by
  unfold mass
  split
  · exact weightLong n hx
  rw [Nat.mul_zero]

theorem totalSplit (hj : j<8) (hn : n≤8^k) :
    total (wt (k+1)) (j*8^k+n)=total (wt (k+1)) (j*8^k)+factor j*total (wt k) n := by
  induction n with
  | zero => simp only [total,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,total,ih (by omega),weightSplit hj hn,total, Nat.mul_add,Nat.add_assoc]

theorem whole (k : Nat) : total (wt k) (8^k)=radixSum^k := by
  induction k with
  | zero =>
    change total (wt 0) 1=_
    rw [total,total,wt,O.s_zero];decide
  | succ k ih =>
    have g (j : Nat) (hj : j<8) :
        total (wt (k+1)) ((j+1)*8^k)=total (wt (k+1)) (j*8^k)+factor j*radixSum^k := by
      rw [Nat.succ_mul,totalSplit hj (Nat.le_refl _),ih]
    rw [Nat.pow_succ',g 7 (by decide),g 6 (by decide),g 5 (by decide),
      g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),g 0 (by decide),
      Nat.zero_mul,total,Nat.zero_add]
    simp only [← Nat.add_mul]
    exact Nat.pow_succ'.symm

theorem shortTotal (n k : Nat) : total (wt (n+k)) (8^k)=den^n*radixSum^k := by
  rw [← whole k]
  exact constantScale (fun _ h => weightLong n h)

theorem goodTotal (n k : Nat) :
    total (mass (n+k)) (8^k)=den^n*total (mass k) (8^k) :=
  constantScale (fun _ h => massLong n h)

theorem splitPrice (hp : p<8^n) (hx : x<8^k) :
    wt (n+k) (p*8^k+x)=wt n p*wt k x := by
  have e : O.s (p*8^k+x)=O.s p+O.s x := O.prefixSum _ _ _ hx
  have a : O.s p≤7*n := O.lowDigits n _ hp
  have b : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price
  rw [e,show 7*(n+k)-(O.s p+O.s x)=7*n-O.s p+(7*k-O.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightWord (hp : p<8^n) (hx : x≤8^k) :
    span (wt (n+k)) (p*8^k) (p*8^k+x)=wt n p*total (wt k) x := by
  have e := shift (wt (n+k)) (p*8^k) 0 x
  simp only [Nat.add_zero,span,total,Nat.sub_zero] at e
  unfold span
  rw [e]
  exact constantScale (fun _ t => splitPrice hp (Nat.lt_of_lt_of_le t hx))

theorem weightScale (k : Nat) (hi : i≤8^n) :
    total (wt (n+k)) (i*8^k)=total (wt n) i*radixSum^k := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have t := weightWord (k:=k) (show i<8^n from hi) (Nat.le_refl _)
    rw [whole,span] at t
    have := extendTotal (wt (n+k)) (Nat.le_add_right (i*8^k) (8^k))
    rw [Nat.succ_mul,total,Nat.add_mul,← ih (by omega)]
    omega

theorem spanScale (k : Nat) (l : i≤j) (hi : j≤8^n) :
    span (wt (n+k)) (i*8^k) (j*8^k)=span (wt n) i j*radixSum^k := by
  rw [span,weightScale k (Nat.le_trans l hi),weightScale k hi,← Nat.sub_mul,span]

theorem massCopy (hj : j<8) (hx : x<8^k) (safe : k-3≤x) :
    factor j*mass k x≤mass (k+1) (j*8^k+x) := by
  by_cases g : Good x
  · rw [goodMass g,goodMass (Cell.preserve hj hx safe g),weightSplit hj hx];omega
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem piece (hj : j<8) (hn : n≤8^k) :
    total (mass (k+1)) (j*8^k)+factor j*total (mass k) n ≤
      total (mass (k+1)) (j*8^k+n)+factor j*(den^k*min n (k-3)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have past := ih (by omega)
    rw [← Nat.add_assoc (j*8^k) n 1,total,total,Nat.mul_add]
    by_cases safe : k-3≤n
    · have := massCopy hj (show n<8^k from hn) safe
      rw [Nat.min_eq_right (by omega : k-3≤n+1)]
      rw [Nat.min_eq_right safe] at past
      omega
    have h : mass k n≤den^k := by
      unfold mass;split
      · exact most hn
      omega
    have := Nat.mul_le_mul_left (factor j) h
    rw [Nat.min_eq_left (by omega : n+1≤k-3),Nat.mul_succ,Nat.mul_add]
    rw [Nat.min_eq_left (by omega : n≤k-3)] at past
    omega

def loss (k : Nat) := den^k*(k-3)

theorem copies (k : Nat) :
    radixSum*total (mass k) (8^k)≤total (mass (k+1)) (8^(k+1))+radixSum*loss k := by
  have one (j : Nat) (hj : j<8) :
      total (mass (k+1)) (j*8^k)+factor j*total (mass k) (8^k)≤
        total (mass (k+1)) ((j+1)*8^k)+factor j*loss k := by
    have g := piece hj (Nat.le_refl (8^k))
    have grow : k<8^k := O.grows k
    rw [Nat.min_eq_right (by omega : k-3≤8^k)] at g
    rw [Nat.succ_mul];exact g
  have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0 (by decide)) (one 1 (by decide)))
    (Nat.add_le_add (one 2 (by decide)) (one 3 (by decide))))
    (Nat.add_le_add (Nat.add_le_add (one 4 (by decide)) (one 5 (by decide)))
      (Nat.add_le_add (one 6 (by decide)) (one 7 (by decide))))
  simp only [Nat.zero_mul,total,Nat.reduceAdd] at sum
  rw [show 8^(k+1)=8*8^k from Nat.pow_succ']
  unfold radixSum
  simp only [Nat.add_mul]
  omega

def margin (k : Nat) := den^k*(2*k-5)

theorem baseMass : radixSum^4≤total (mass 4) (8^4) := by
  rw [← whole 4]
  apply Cell.mono
  intro x lt
  have g : Good x := by
    intro z hz
    have : O.s z≤56 := O.lowDigits 8 z (by change z<8^8;omega)
    omega
  rw [goodMass g];omega

theorem marginStep {k : Nat} (hk : 4≤k) :
    margin (k+1)+radixSum*loss k≤radixSum*margin k := by
  unfold margin loss
  rw [Nat.pow_succ, Nat.mul_assoc (den^k),Nat.mul_left_comm radixSum,
    Nat.mul_left_comm radixSum]
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have grow : 4*den≤radixSum := by decide +kernel
  have g := Nat.mul_le_mul_right (k-2) grow
  rw [Nat.mul_assoc 4] at g
  have h := Nat.mul_le_mul_left den (show 2*(k+1)-5≤4*(k-2) by omega)
  rw [Nat.mul_left_comm den 4] at h
  have top := Nat.le_trans h g
  rw [show 2*k-5=k-2+(k-3) by omega,Nat.mul_add radixSum]
  exact Nat.add_le_add_right top _

theorem initialStep {k : Nat} (eq : k=4) :
    995*radixSum^k+1000*margin k≤1000*total (mass k) (8^k) := by
  rw [eq]
  have numeric : 995*radixSum^4+1000*margin 4≤1000*radixSum^4 := by decide +kernel
  exact Nat.le_trans numeric (Nat.mul_le_mul_left 1000 baseMass)

theorem withMargin {k : Nat} (hk : 4≤k) :
    995*radixSum^k+1000*margin k≤1000*total (mass k) (8^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=3
    · exact initialStep (by omega : k.succ=4)
    have h := Nat.mul_le_mul_left radixSum (ih (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm radixSum 995,Nat.mul_left_comm radixSum 1000,
      Nat.mul_left_comm radixSum 1000 (total _ _)] at h
    have := marginStep (by omega : 4≤k)
    have := copies k
    rw [show radixSum^k.succ=radixSum*radixSum^k from Nat.pow_succ']
    omega

theorem lower {k : Nat} (hk : 4≤k) :
    995*radixSum^k≤1000*total (mass k) (8^k) :=
  Nat.le_trans (Nat.le_add_right _ _) (withMargin hk)

theorem goodBound {k : Nat} (hk : 4≤k) (n : Nat) :
    995*(den^n*radixSum^k)≤1000*total (mass (n+k)) (8^k) := by
  have g := Nat.mul_le_mul_left (den^n) (lower hk)
  rw [goodTotal,Nat.mul_left_comm 995,Nat.mul_left_comm 1000]
  exact g

theorem keep (hk : 40≤k) :
    994*radixSum^k≤1000*span (mass k) (8^(k-12)) (8^k) := by
  have base := lower (show 4≤k by omega)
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

theorem each (hk : 40≤k) (hn : n≤8) (hp : p<8^n) :
    994*radixSum^k*wt n p≤1000*span (mass (n+k)) (p*8^k+8^(k-12)) ((p+1)*8^k) := by
  have le := Nat.mul_le_mul_left (wt n p) (keep hk)
  rw [Nat.mul_comm (wt n p),Nat.mul_left_comm _ 1000] at le
  rw [Nat.succ_mul p,shift]
  apply Nat.le_trans le
  apply Nat.mul_le_mul_left
  rw [← spanMul]
  apply spanMono
  intro t low high
  by_cases g : Good t
  · rw [goodMass g,goodMass (Grid.copyGood hk (Nat.lt_of_lt_of_le hp (O.pow_mono hn)) low high g),splitPrice hp high];omega
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem range (hk : 40≤k) (hn : n≤8) (lt : x<y) (lim : y≤8^n) :
    994*radixSum^k*span (wt n) x y≤
      1000*span (mass (n+k)) (x*8^k+8^(k-12)) (y*8^k) := by
  induction y with
  | zero => omega
  | succ y ih =>
    have step := each hk hn (show y<8^n from lim)
    have e : span (wt n) y (y+1)=wt n y := by rw [span,total];omega
    by_cases last : x=y
    · subst x;rw [e];exact step
    have t := ih (by omega) (by omega)
    have a := Nat.mul_le_mul_right (8^k) (show x+1≤y by omega)
    rw [Nat.succ_mul x] at a
    have s : 8^(k-12)≤8^k := O.pow_mono (Nat.sub_le _ _)
    have u : y*8^k≤(y+1)*8^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [join _ (show x≤y by omega) (Nat.le_succ _),e,Nat.mul_add,
      join (mass (n+k)) (show x*8^k+8^(k-12)≤y*8^k by omega) u,Nat.mul_add]
    exact Nat.add_le_add t (Nat.le_trans step (Nat.mul_le_mul_left _
      (contained _ (Nat.le_add_right _ _) (Nat.le_refl _))))

/-- Exact evaluation by five octal digits avoids reducing a sum
    with tens of thousands of summands in each numerical test. -/
def quick : Nat → Nat → Nat
  | 0,n => if n=0 then 0 else 1
  | k+1,n =>
    let d := n/8^k
    total factor d*radixSum^k + factor d*quick k (n%8^k)

theorem quickCorrect (hi : x≤8^k) : quick k x=total (wt k) x := by
  induction k generalizing x with
  | zero =>
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · rfl
    exact (whole 0).symm
  | succ k ih =>
    let d := x/8^k
    let r := x%8^k
    have pos : 0<8^k := O.pow_pos _
    have lim : r<8^k := Nat.mod_lt _ pos
    have e : d*8^k+r=x := by unfold d r;rw [Nat.mul_comm,Nat.div_add_mod]
    have small : d≤8 := by
      by_cases lt : d≤8
      · exact lt
      have b := Nat.mul_le_mul_right (8^k) (show 9≤d by omega)
      rw [Nat.pow_succ] at hi
      omega
    have part (t : Nat) (h : t≤8) :
        total (wt (k+1)) (t*8^k)=total factor t*radixSum^k := by
      induction t with
      | zero => simp [total]
      | succ t it =>
        rw [Nat.succ_mul,totalSplit h (Nat.le_refl _),it (by omega),whole,
          total,Nat.add_mul]
    rw [quick]
    change total factor d*_+factor d*quick k r=_
    rw [ih (Nat.le_of_lt lim)]
    by_cases lt : d<8
    · conv => rhs;arg 2;rw [← e]
      rw [totalSplit lt (Nat.le_of_lt lim),part d small]
    have z : r=0 := by
      have := (show x≤8*8^k by rw [← Nat.pow_succ'];exact hi)
      rw [show d=8 by omega] at e;omega
    rw [z,Nat.add_zero] at e
    rw [z,total,Nat.mul_zero,Nat.add_zero,← part d small,e]

end Classification.Octal.Cubic

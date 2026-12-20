import ZeroCycle.Transfer
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem smallF (w : Nat) (h : w≤D+D/2) : R.F w≤2*D := by
  have d := R.base
  unfold F
  by_cases u : w<b
  · rw [R.small w u];omega
  have t := R.digit 1 (w-b) (by omega)
  rw [Nat.mul_one,show b+(w-b)=w by omega,R.small 1 R.nontriv] at t
  omega

theorem extraWeight {x m a : Nat} (hm : m<b) (pa : 0<a)
    (l : m*R.B+a*R.M≤x+D+D/2+1) (r : x<(m+1)*R.B) : m+a≤R.s x := by
  have d := R.low
  have z := R.squareLarge
  have p : 0<R.M := R.pow_pos _
  have a1 : (b*m+a)*R.M≤x+D+D/2+1 := by
    rw [Nat.add_mul,Nat.mul_comm b,Nat.mul_assoc,← R.Bmul];omega
  have a2 : x<(b*m+b)*R.M := by
    rw [Nat.add_mul,Nat.mul_comm b,Nat.mul_assoc,← R.Bmul]
    rw [Nat.succ_mul] at r;omega
  let n := x/R.M
  let i := x%R.M
  have f : n<b*m+b := (Nat.div_lt_iff_lt_mul p).mpr a2
  have e : n*R.M+i=x := by unfold n i;rw [Nat.mul_comm,Nat.div_add_mod]
  have g : m*R.B≤x ∨ a=0 := by
    by_cases u : a=0
    · omega
    have := Nat.le_mul_of_pos_left R.M (by omega : 0<a)
    omega
  have mn : b*m≤n := (Nat.le_div_iff_mul_le p).mpr (by
    rw [Nat.mul_comm b,Nat.mul_assoc,← R.Bmul];omega)
  have t := R.splitDigit x 2
  change R.s x=R.s n+R.s i at t
  have u := R.digit m (n-b*m) (by omega)
  rw [Nat.add_sub_of_le mn,R.small _ hm] at u
  by_cases done : b*m+a≤n
  · omega
  have inc := Nat.mul_le_mul_right R.M (by omega : n+1≤b*m+a)
  have lt := Nat.mod_lt x p
  change i<R.M at lt
  have gt : n+1=b*m+a := by
    by_cases far : n+2≤b*m+a
    · have v := Nat.mul_le_mul_right R.M far
      rw [Nat.add_mul] at v;omega
    omega
  rw [Nat.succ_mul] at inc
  have := R.s_pos i (by omega)
  omega

theorem extraGroup {v : Nat → Int} (r : R.Rising v) (q e m a : Nat)
    (hq : q≤3) (he : e<b) (hm : m<b) (ha : 0<a) (ua : a<b)
    (h : q+e+2≤D/2+m+a)
    (init : (↑(m*R.B+a*R.M:Nat):Int)≤v (q*R.B+(e+1)*R.M))
    (small : ∀ j≤R.M, v (q*R.B+e*R.M+j)<((m+1)*R.B:Nat)) :
    ∀ j≤R.M, 0≤v (q*R.B+e*R.M+j) ∧ m+a≤R.s (v (q*R.B+e*R.M+j)).toNat := by
  let A := m*R.B+a*R.M
  let C := q*R.B+e*R.M
  have d := R.base
  have ua' := R.low
  have f : R.M≤a*R.M := Nat.le_mul_of_pos_left _ ha
  have := R.squareLarge
  have lo : D+D/2+1<A := by unfold A;omega
  have near : R.s (A-1)=m+(a-1)+2*D := by
    have u := R.belowPrefix (b*m+a) 2 (by omega)
    change R.s ((b*m+a)*R.M-1)=_ at u
    rw [Nat.add_mul,Nat.mul_comm b,Nat.mul_assoc,← R.Bmul,
      show m*b+a-1=b*m+(a-1) by rw [Nat.mul_comm m];omega,R.digit _ _ (by omega),R.small _ hm] at u
    unfold A;omega
  have bound (n j : Nat) (eq : j+n=R.M) :
      (A:Int)≤v (C+j)+D+(D/2:Nat)+1 := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at eq
      rw [Nat.succ_mul,← Nat.add_assoc] at init
      subst j;unfold A C;omega
    | succ n ih =>
      have z := ih (j+1) (by omega)
      rw [← Nat.add_assoc] at z
      have p := R.groupDigits (q:=q) (e:=e) (by omega) he (by omega : j<R.M)
      have t := R.lowDigits 2 j (by change j<R.M;omega)
      have i : C+j<5*R.B := by
        have l := Nat.mul_le_mul_right R.M he
        rw [Nat.succ_mul,← R.Bmul] at l
        have := Nat.mul_le_mul_right R.B hq
        unfold C;omega
      have g := (r.positive _ i (by omega)).2
      change R.s (C+j)=_ at p
      by_cases hi : (A:Int)≤v (C+j+1)
      · have s := small (j+1) (by omega)
        change v (C+(j+1))<_ at s
        rw [← Nat.add_assoc] at s
        have := R.extraWeight hm ha (x:=(v (C+j+1)).toNat) (by unfold A at *;omega) (by omega)
        omega
      let w := A-1-(v (C+j+1)).toNat
      have u := R.smallF w (by unfold w;omega)
      have a := R.subadd (v (C+j+1)).toNat w
      rw [show (v (C+j+1)).toNat+w=A-1 by unfold w;omega,near] at a
      unfold F w at *
      omega
  intro j hj
  have x := bound (R.M-j) j (by omega)
  change _≤v (C+j)+_+_+_ at x
  exact ⟨by unfold C at *;omega,R.extraWeight hm ha (by unfold C A at *;omega)
    (by have := small j hj;unfold C at *;omega)⟩

def gain (M J : Nat) := (M-1)*J+(M-1)/2-1

theorem groupGain {v : Nat → Int} (r : R.Rising v) (q e m a J : Nat)
    (hq : q≤3) (he : e<b) (hm : m<b) (ua : a<b)
    (budget : J+q+e+2=D/2+m+a)
    (init : R.levelAt m≤v (q*R.B+(e+1)*R.M))
    (ia : 0<a → (↑(m*R.B+a*R.M:Nat):Int)≤v (q*R.B+(e+1)*R.M))
    (endLow : v (q*R.B+e*R.M)<R.levelAt (m+1)) :
    v (q*R.B+(e+1)*R.M)+gain R.M J ≤ v (q*R.B+e*R.M) := by
  have d := R.low
  have bnd := R.base
  have l := Nat.mul_le_mul_right R.M he
  rw [Nat.succ_mul,← R.Bmul] at l
  have u := Nat.mul_le_mul_right R.B hq
  have small (j : Nat) (hj : j≤R.M) : v (q*R.B+e*R.M+j)<R.levelAt (m+1) := by
    by_cases z : R.levelAt (m+1) ≤ v (q*R.B+e*R.M+j)
    · have := R.persistent r (m+1) (by omega : q*R.B+e*R.M≤q*R.B+e*R.M+j) (by omega) z
      omega
    omega
  have g := R.gainGroup r q e (m+a) hq he (by omega) (by
    intro j hj
    rw [Nat.add_assoc (q*R.B+e*R.M)]
    by_cases z : 0<a
    · have t := R.extraGroup r q e m a hq he hm z ua (by omega) (ia z)
        (by intro i hi;have := small _ hi;unfold levelAt at *;omega) (j+1) hj
      exact ⟨Or.inr t.1,t.2⟩
    rw [show m+a=m by omega]
    apply R.levelWeight
    · exact R.persistent r m (by rw [Nat.succ_mul e];omega) (by rw [Nat.succ_mul e];omega) init
    have := small (j+1) hj
    have := Nat.mul_le_mul_right R.B (show m+1≤b from hm)
    unfold levelAt at *
    omega)
  have := R.squareLarge
  have z := Int.mul_le_mul_of_nonneg_left
    (show 2*(J:Int)+1≤D-3-2*((q:Int)+e-((m+a:Nat):Int)) by omega)
    (by omega : 0≤(R.M:Int)-1)
  rw [show (R.M:Int)-1=((R.M-1:Nat):Int) by omega] at z g
  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm _ 2] at z
  rw [← Int.natCast_mul] at z
  unfold gain
  omega

/-- Input n represents the lower bound n−loss. -/
def levelStep (d q e n : Nat) : Nat :=
  let baseN := d+1
  let M := baseN^2
  let B := baseN*M
  let m := n/B
  let a := (n-m*B-(2*baseN+5))/M
  if d≤m then m*B else
    if d/2+m+a<q+e+2 then m*B
    else min ((m+1)*B) (n+gain M (d/2+m+a-(q+e+2)))

theorem advanceLevel {v : Nat → Int} (r : R.Rising v) (q e n : Nat)
    (hq : q≤3) (he : e<b)
    (init : (n:Int)≤v (q*R.B+(e+1)*R.M)+R.loss) :
    (levelStep D q e n:Int) ≤ v (q*R.B+e*R.M)+R.loss := by
  let m := n/R.B
  let a := (n-m*R.B-R.loss)/R.M
  have l := Nat.mul_le_mul_right R.M he
  rw [Nat.succ_mul,← R.Bmul] at l
  have u := Nat.mul_le_mul_right R.B hq
  have d := R.base
  have h : m*R.B≤n := Nat.div_mul_le_self _ _
  have z : n<(m+1)*R.B := (Nat.div_lt_iff_lt_mul (R.pow_pos 3)).mp (by exact Nat.lt_succ_self _)
  have enter : R.levelAt m≤v (q*R.B+(e+1)*R.M) := by unfold levelAt;omega
  have stay := R.persistent r m (by rw [Nat.succ_mul e];omega : q*R.B+e*R.M≤q*R.B+(e+1)*R.M)
      (by rw [Nat.succ_mul e];omega) enter
  unfold levelAt at stay
  unfold levelStep
  dsimp only
  rw [← d]
  rw [show b*b^2=R.B from R.Bmul.symm]
  change ((if D≤m then m*R.B else if D/2+m+a<q+e+2 then m*R.B
    else min ((m+1)*R.B) (n+gain R.M (D/2+m+a-(q+e+2))):Nat):Int) ≤ _
  split
  · omega
  split
  · omega
  by_cases finish : R.levelAt (m+1)≤v (q*R.B+e*R.M)
  · unfold levelAt at finish;omega
  have ua : a<b := by
    apply (Nat.div_lt_iff_lt_mul (show 0<R.M from R.pow_pos _)).mpr
    rw [← R.Bmul]
    rw [Nat.succ_mul] at z
    omega
  have t := R.groupGain r q e m a (D/2+m+a-(q+e+2)) hq he (by omega) ua
    (by omega) enter (by
      intro pos
      have := Nat.div_mul_le_self (n-m*R.B-R.loss) R.M
      change a*R.M≤_ at this
      have := Nat.le_mul_of_pos_left R.M pos
      have := R.squareLarge
      omega) (by omega)
  omega

def levelRun (d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let i := 4*(d+1)-(j+1)
    levelStep d (i/(d+1)) (i%(d+1)) (levelRun d j)

theorem levelRunBound {v : Nat → Int} (r : R.Rising v) (j i : Nat) (eq : i+j=4*b) :
    (levelRun D j:Int)≤v (i*R.M)+R.loss := by
  induction j generalizing i with
  | zero =>
    have := R.levelZero r
    unfold levelAt at this
    rw [levelRun,show i=4*b by omega,Nat.mul_assoc,← R.Bmul]
    omega
  | succ j ih =>
    let q := i/b
    let e := i%b
    have z : q*b+e=i := by unfold q e;rw [Nat.mul_comm,Nat.div_add_mod]
    have a : q*R.B+e*R.M=i*R.M := by rw [← z,R.Bmul,Nat.add_mul,Nat.mul_assoc]
    have t := R.advanceLevel r q e (levelRun D j)
      (by have := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : i<4*b);unfold q;omega)
      (Nat.mod_lt i R.pos) (by rw [Nat.succ_mul,← Nat.add_assoc,a,← Nat.succ_mul];exact ih (i+1) (by omega))
    rw [a] at t
    rw [levelRun,← R.base,show 4*b-(j+1)=i by omega]
    exact t

def reachesGap (d : Nat) : Bool :=
  let r := d+1
  decide ((d*(d/4+6-1)+1)*(r^2+2*r)+(2*r+5) ≤ levelRun d (4*r))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem shortCheck (d : Nat) (l : 16≤d) (u : d<32) : reachesGap d=true := by
  rcases (show d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30 ∨ d=31 by omega) with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide +kernel

theorem smallGap {v : Nat → Int} (r : R.Rising v) (h : D<32) : (R.Δ:Int)≤v 0 := by
  have t := R.levelRunBound r (4*b) 0 (by omega)
  rw [Nat.zero_mul] at t
  have e := shortCheck _ R.low h
  unfold reachesGap at e
  dsimp only at e
  rw [← R.base] at e
  have := of_decide_eq_true e
  unfold Δ p₀ k₀ M loss at *
  rw [show D/4+3+3=D/4+6 by omega]
  omega
end ZeroCycle.Radix

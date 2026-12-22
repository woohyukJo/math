import Classification.Six.Strip

namespace Classification.Six
open ZeroCycle.Short

/- Write A=6^(n+1), Q=6^n. At the front of a row a small
    offset follows the reverse ceiling. The alternative tracks
    its distance from 3Q in a nonnegative comparison. -/
namespace Front

def drift (n : Nat) := 6^(n+1)-5*(n+1)+2

structure Roof (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ t, 5*(n+1)+3≤f t
  high : ∀ t, f t≤6*(n+1)
  next : ∀ t x, x≤f (t+1) → x+R.s x+3≤f t+R.s t

theorem roofs : ∃ L, ∀ n≥L, ∃ f, Roof n f := by
  obtain ⟨T,est⟩ := Reverse.sharp R 3 1
  refine ⟨T+64,?_⟩
  intro n hn
  obtain ⟨E,lim,rev⟩ := est (5*(n+1)+3) (by omega)
  change 6*E≤5*(n+1)+3 at lim
  obtain ⟨f,g⟩ := rev 3 (by decide)
  refine ⟨f,fun t => (g t).1,fun t => ?_,?_⟩
  · have := (g t).2.1;omega
  intro t x hx
  have b := (g t).2.2 x hx (by intro bad;cases bad)
  unfold Radix.F at b;omega

def History (n : Nat) (f : Nat → Nat) (i u : Nat) :=
  u≤f (6^(n+1)-i) ∨
    ∃ j z, (j=0 ∨ z≤5*n+20) ∧ Strip n j z i (3*6^n-1-u)

variable {n u v i j a b x y : Nat} {f : Nat → Nat}

theorem digits (low : u<3*6^n) : R.s (3*6^n-1-u)+R.s u+3=5*(n+1) := by
  have h : R.s (6^(n+1)-1-u)+R.s u=5*(n+1) :=
    R.complement _ _ (by change u<6^(n+1);rw [Nat.pow_succ'];omega)
  let z := 3*6^n-1-u
  have lt : z<3*6^n := by unfold z;omega
  have d : R.s (3*6^n+z)=3+R.s z := by
    have cap : z/6^n<3 := (Nat.div_lt_iff_lt_mul (show 0<6^n from R.pow_pos _)).mpr lt
    have split : R.s z=R.s (z/6^n)+R.s (z%6^n) := R.splitDigit z n
    have eq : R.s ((3+z/6^n)*6^n+z%6^n)=R.s (3+z/6^n)+R.s (z%6^n) :=
      R.prefixSum _ _ _ (Nat.mod_lt _ (R.pow_pos _))
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/6^n),Nat.div_add_mod,
      R.small (3+z/6^n) (by change _<6;omega)] at eq
    rw [R.small (z/6^n) (by change _<6;omega)] at split
    omega
  rw [Nat.pow_succ',show 6*6^n-1-u=3*6^n+z by unfold z;omega,d] at h
  change R.s z+R.s u+3=_
  omega

theorem along (roof : Roof n f) (time : i<6^(n+1))
    (old : u<3*6^n → History n f i u) (low : v<3*6^n)
    (rule : v+5*(n+1)=u+R.s u+2+R.s i) : History n f (i+1) v := by
  by_cases start : u<3*6^n
  · rcases old start with h|⟨t,z,e,p⟩
    · let j := 6^(n+1)-(i+1)
      have g : R.s (6^(n+1)-1-i)+R.s i=5*(n+1) := R.complement _ _ time
      rw [show 6^(n+1)-1-i=j by unfold j;omega] at g
      have b := roof.next j u (by rw [show j+1=6^(n+1)-i by unfold j;omega];exact h)
      left;change v≤f j;omega
    have d := digits start
    exact .inr ⟨t,z,e,.step p (by omega) (by omega)⟩
  exact .inr ⟨i+1,_,.inr (by omega),.start (by omega)⟩

theorem transfer (hn : 22≤n) (roof : Roof n f) (time : i≤6^(n+1))
    (low : v<3*6^n) (start : b<6^(n+1))
    (old : b<3*6^n → History n f a b)
    (hit : R.T (drift n) (a*6^(n+1)+b)=i*6^(n+1)+v) : History n f i v := by
  have big : 300*n+600<6^n := Reverse.growth R _ (by omega)
  have pow : 6^(n+1)=6*6^n := Nat.pow_succ'
  have step : a*6^(n+1)+b+R.s a+R.s b+drift n=i*6^(n+1)+v := by
    have d : R.s (a*6^(n+1)+b)=R.s a+R.s b := R.prefixSum a _ _ start
    unfold Radix.T Radix.F at hit
    rw [d,← Nat.add_assoc] at hit
    exact hit
  unfold drift at step
  have lt : a<i := by
    by_cases front : i≤a
    · have := Nat.mul_le_mul_right (6^(n+1)) front;omega
    omega
  by_cases next : i=a+1
  · subst i;rw [Nat.succ_mul a] at step
    exact along roof (by omega) old low (by omega)
  have mul := Nat.mul_le_mul_right (6^(n+1)) (show a+1+1≤i by omega)
  rw [Nat.succ_mul,Nat.succ_mul] at mul
  have da : R.s a≤5*(n+1) := R.lowDigits _ a (by change a<6^(n+1);omega)
  have db : R.s b≤5*(n+1) := R.lowDigits _ b start
  have := roof.low (6^(n+1)-i)
  left;omega

theorem follow (hn : 22≤n) (roof : Roof n f) (start : u≤6^(n+1)+5*(n+1)+3)
    (time : i≤6^(n+1)) (low : v<3*6^n)
    (hit : R.Reaches (drift n) u (i*6^(n+1)+v)) : History n f i v := by
  obtain ⟨k,g⟩ := hit
  induction k generalizing i v with
  | zero =>
    change u=i*6^(n+1)+v at g
    by_cases first : i=0
    · exact .inr ⟨i,_,.inl first,.start (by omega)⟩
    have := Nat.le_mul_of_pos_left (6^(n+1)) (by omega : 0<i)
    have := roof.low (6^(n+1)-i)
    left;omega
  | succ k ih =>
    rw [Radix.iter_add _ k 1] at g
    let z := Radix.iter (R.T (drift n)) k u
    let a := z/6^(n+1)
    let b := z%6^(n+1)
    have pos : 0<6^(n+1) := R.pow_pos _
    have e : z=a*6^(n+1)+b := by unfold a b;rw [Nat.mul_comm,Nat.div_add_mod]
    have cap : b<6^(n+1) := Nat.mod_lt _ pos
    change R.T (drift n) z=_ at g
    rw [e] at g
    apply transfer hn roof time low cap _ g
    intro small
    have le : a≤i := by
      by_cases bad : i<a
      · have := Nat.mul_le_mul_right (6^(n+1)) bad
        rw [Nat.succ_mul] at this
        have pow : 6^(n+1)=6*6^n := Nat.pow_succ'
        unfold Radix.T Radix.F at g;omega
      omega
    exact ih (by omega) small e

theorem backTag (p : Strip n i x j y) (tag : Tagged 1 1 0 j y) : Tagged 1 1 0 i x := by
  induction p with
  | start => exact tag
  | @step t v z past eq _ ih =>
    apply ih
    have := residue v
    have := residue t
    unfold Tagged phase side at *
    split at tag <;> split <;> omega

/-- Before the coefficient-two block, a shifted residue in A
    excludes the middle band. No first-visit hypothesis is needed. -/
theorem separation : ∃ L, ∀ n≥L, ∀ u v, u≤6^(n+1)+5*(n+1)+3 →
    R.Reaches (drift n) u (6^(n+1)*6^(n+1)+v) → (v%5=0 ∨ v%5=2) →
    v≤6*(n+1) ∨ 6^n≤v := by
  obtain ⟨L,g⟩ := roofs
  refine ⟨L+22,?_⟩
  intro n hn u v low path lab
  by_cases ok : 6^n≤v
  · exact .inr ok
  obtain ⟨f,roof⟩ := g n (by omega)
  rcases follow (by omega) roof low (Nat.le_refl _) (by omega) path with
    small|⟨j,z,init,p⟩
  · exact .inl (Nat.le_trans small (roof.high _))
  have tag : Tagged 1 1 0 (6^(n+1)) (3*6^n-1-v) := by
    have := power n
    unfold Tagged phase side
    rw [Nat.pow_succ',if_pos (by omega : 6*6^n%2=0)];omega
  have b := p.squeeze (by omega) (backTag p tag) init
  omega

end Front
end Classification.Six

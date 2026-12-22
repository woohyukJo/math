import Classification.Decimal.PairCycle.Strip

namespace Classification.Decimal.PairCycle
open ZeroCycle.Short

/- Write A=10^(n+1), Q=10^n. At the front of a row a small
    offset follows the reverse ceiling. The alternative tracks
    its distance from 3Q in a nonnegative comparison. -/
namespace Front

def drift (n : Nat) := 10^(n+1)-9*(n+1)+7

structure Roof (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ t, 9*(n+1)+7≤f t
  high : ∀ t, f t≤11*(n+1)
  next : ∀ t x, x≤f (t+1) → x+D.s x+7≤f t+D.s t

theorem roofs : ∃ L, ∀ n≥L, ∃ f, Roof n f := by
  obtain ⟨T,est⟩ := Reverse.sharp D 7 1
  refine ⟨T+64,?_⟩
  intro n hn
  obtain ⟨E,lim,rev⟩ := est (9*(n+1)+7) (by omega)
  change 10*E≤9*(n+1)+7 at lim
  obtain ⟨f,g⟩ := rev 7 (by decide)
  refine ⟨f,fun t => (g t).1,fun t => ?_,?_⟩
  · have := (g t).2.1;omega
  intro t x hx
  have b := (g t).2.2 x hx (by intro bad;cases bad)
  unfold Radix.F at b;omega

def History (n : Nat) (f : Nat → Nat) (i u : Nat) :=
  u≤f (10^(n+1)-i) ∨
    ∃ j z, (j=0 ∨ z≤9*n+40) ∧ Strip n j z i (3*10^n-1-u)

variable {n u v i j a b x y : Nat} {f : Nat → Nat}

theorem digits (low : u<3*10^n) : D.s (3*10^n-1-u)+D.s u+7=9*(n+1) := by
  have h : D.s (10^(n+1)-1-u)+D.s u=9*(n+1) :=
    D.complement _ _ (by change u<10^(n+1);rw [Nat.pow_succ'];omega)
  let z := 3*10^n-1-u
  have lt : z<3*10^n := by unfold z;omega
  have d : D.s (7*10^n+z)=7+D.s z := by
    have cap : z/10^n<3 := (Nat.div_lt_iff_lt_mul (show 0<10^n from D.pow_pos _)).mpr lt
    have split : D.s z=D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
    have eq : D.s ((7+z/10^n)*10^n+z%10^n)=D.s (7+z/10^n)+D.s (z%10^n) :=
      D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod,
      D.small (7+z/10^n) (by change _<10;omega)] at eq
    rw [D.small (z/10^n) (by change _<10;omega)] at split
    omega
  rw [Nat.pow_succ',show 10*10^n-1-u=7*10^n+z by unfold z;omega,d] at h
  change D.s z+D.s u+7=_
  omega

theorem along (roof : Roof n f) (time : i<10^(n+1))
    (old : u<3*10^n → History n f i u) (low : v<3*10^n)
    (rule : v+9*(n+1)=u+D.s u+7+D.s i) : History n f (i+1) v := by
  by_cases start : u<3*10^n
  · rcases old start with h|⟨t,z,e,p⟩
    · let j := 10^(n+1)-(i+1)
      have g : D.s (10^(n+1)-1-i)+D.s i=9*(n+1) := D.complement _ _ time
      rw [show 10^(n+1)-1-i=j by unfold j;omega] at g
      have b := roof.next j u (by rw [show j+1=10^(n+1)-i by unfold j;omega];exact h)
      left;change v≤f j;omega
    have d := digits start
    exact .inr ⟨t,z,e,.step p (by omega) (by omega)⟩
  exact .inr ⟨i+1,_,.inr (by omega),.start (by omega)⟩

theorem transfer (hn : 22≤n) (roof : Roof n f) (time : i≤10^(n+1))
    (low : v<3*10^n) (start : b<10^(n+1))
    (old : b<3*10^n → History n f a b)
    (hit : D.T (drift n) (a*10^(n+1)+b)=i*10^(n+1)+v) : History n f i v := by
  have big : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have pow : 10^(n+1)=10*10^n := Nat.pow_succ'
  have step : a*10^(n+1)+b+D.s a+D.s b+drift n=i*10^(n+1)+v := by
    have d : D.s (a*10^(n+1)+b)=D.s a+D.s b := D.prefixSum a _ _ start
    unfold Radix.T Radix.F at hit
    rw [d,← Nat.add_assoc] at hit
    exact hit
  unfold drift at step
  have lt : a<i := by
    by_cases front : i≤a
    · have := Nat.mul_le_mul_right (10^(n+1)) front;omega
    omega
  by_cases next : i=a+1
  · subst i;rw [Nat.succ_mul a] at step
    exact along roof (by omega) old low (by omega)
  have mul := Nat.mul_le_mul_right (10^(n+1)) (show a+1+1≤i by omega)
  rw [Nat.succ_mul,Nat.succ_mul] at mul
  have da : D.s a≤9*(n+1) := D.lowDigits _ a (by change a<10^(n+1);omega)
  have db : D.s b≤9*(n+1) := D.lowDigits _ b start
  have := roof.low (10^(n+1)-i)
  left;omega

theorem follow (hn : 22≤n) (roof : Roof n f) (start : u≤10^(n+1)+9*(n+1)+7)
    (time : i≤10^(n+1)) (low : v<3*10^n)
    (hit : D.Reaches (drift n) u (i*10^(n+1)+v)) : History n f i v := by
  obtain ⟨k,g⟩ := hit
  induction k generalizing i v with
  | zero =>
    change u=i*10^(n+1)+v at g
    by_cases first : i=0
    · exact .inr ⟨i,_,.inl first,.start (by omega)⟩
    have := Nat.le_mul_of_pos_left (10^(n+1)) (by omega : 0<i)
    have := roof.low (10^(n+1)-i)
    left;omega
  | succ k ih =>
    rw [Radix.iter_add _ k 1] at g
    let z := Radix.iter (D.T (drift n)) k u
    let a := z/10^(n+1)
    let b := z%10^(n+1)
    have pos : 0<10^(n+1) := D.pow_pos _
    have e : z=a*10^(n+1)+b := by unfold a b;rw [Nat.mul_comm,Nat.div_add_mod]
    have cap : b<10^(n+1) := Nat.mod_lt _ pos
    change D.T (drift n) z=_ at g
    rw [e] at g
    apply transfer hn roof time low cap _ g
    intro small
    have le : a≤i := by
      by_cases bad : i<a
      · have := Nat.mul_le_mul_right (10^(n+1)) bad
        rw [Nat.succ_mul] at this
        have pow : 10^(n+1)=10*10^n := Nat.pow_succ'
        unfold Radix.T Radix.F at g;omega
      omega
    exact ih (by omega) small e

theorem backTag (p : Strip n i x j y) (tag : Tag 0 6 j y) : Tag 0 6 i x := by
  induction p with
  | start => exact tag
  | @step t v z past eq _ ih =>
    apply ih
    have := residue v
    have := residue t
    unfold Tag at *
    split at tag <;> split <;> omega

/-- A whole excluded range on the phase-6 side of the next block.
    No first-passage assumption is needed. -/
theorem separation : ∃ L, ∀ n≥L, ∀ u v, u≤10^(n+1)+9*(n+1)+7 →
    D.Reaches (drift n) u (10^(n+1)*10^(n+1)+v) → v%9=3 →
    v≤11*(n+1) ∨ 10^n≤v := by
  obtain ⟨L,g⟩ := roofs
  refine ⟨L+22,?_⟩
  intro n hn u v low path lab
  by_cases ok : 10^n≤v
  · exact .inr ok
  obtain ⟨f,roof⟩ := g n (by omega)
  rcases follow (by omega) roof low (Nat.le_refl _) (by omega) path with
    small|⟨j,z,init,p⟩
  · exact .inl (Nat.le_trans small (roof.high _))
  have tag : Tag 0 6 (10^(n+1)) (3*10^n-1-v) := by
    have := power n
    rw [Tag,Nat.pow_succ',if_pos (by omega : 10*10^n%2=0)];omega
  have b := p.squeeze (by omega) (backTag p tag) init
  have : 10^n=10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ=n by omega]
  omega

end Front
end Classification.Decimal.PairCycle

import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

private theorem below {b m r : Nat} (coef : 1≤b ∧ b≤6) (fit : r<7^m) :
    R.s (b*7^m-1-r)+R.s r=b-1+6*m := by
  have eq : (b-1)*7^m+7^m=b*7^m := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  have sum : R.s ((b-1)*7^m+(7^m-1-r))=R.s (b-1)+R.s (7^m-1-r) :=
    R.prefixSum _ m _ (by change _<7^m;omega)
  have comp : R.s (7^m-1-r)+R.s r=6*m := R.complement _ _ fit
  rw [show b*7^m-1-r=(b-1)*7^m+(7^m-1-r) by omega,sum,
    R.small (b-1) (by change _<7;omega),Nat.add_assoc,comp]

/-- A fall below the attained level is charged to the reverse clock.
    Until the next repeat its deficit stays in the same suffix. -/
theorem retain {h c i j b m : Nat} {f : Nat → Nat} {v : Nat → Int}
    (s : Scale h f) (g : Flow h c v) (coef : 1≤b ∧ b≤6)
    (scale : m+1=h ∨ m+2=h) (lo : i≤j) (hi : j≤7^(m+1))
    (hit : ((b*7^m:Nat):Int)≤v i)
    (clean : ∀ t, i≤t → t<j → ¬Repeat h c t (v t)) :
    ((b*7^m:Nat):Int)≤v j+(7*h:Nat)+1 := by
  have hh := s.big
  have hc := g.coeff
  have room : 300*m+600<7^m := Reverse.growth R _ (by omega)
  have large : 7^m≤b*7^m := Nat.le_mul_of_pos_left _ coef.1
  have endTime : 7^(m+1)≤7^h := R.pow_mono (by omega : m+1≤h)
  suffices keep : ∀ t, i≤t → t≤j → ((b*7^m:Nat):Int)≤v t+(f (7^(m+1)-t):Int)+1 by
    have := keep j lo (Nat.le_refl _)
    have := s.high (7^(m+1)-j)
    omega
  intro t start stop
  induction t with
  | zero =>
    rw [show i=0 by omega] at hit
    omega
  | succ t ih =>
    by_cases eq : i=t+1
    · rw [eq] at hit;omega
    have last := ih (by omega) (by omega)
    have lim := s.high (7^(m+1)-t)
    have pos : 0≤v t := by omega
    have step := g.plain (by omega : t<7^h) (clean t (by omega) (by omega))
    rw [trial,if_pos pos] at step
    let u := 7^(m+1)-(t+1)
    change ((b*7^m:Nat):Int)≤v (t+1)+(f u:Int)+1
    have clock : R.s u+R.s t=6*(m+1) := by
      unfold u
      rw [show 7^(m+1)-(t+1)=7^(m+1)-1-t by omega]
      exact R.complement _ _ (by change t<7^(m+1);omega)
    by_cases top : ((b*7^m:Nat):Int)≤v t
    · have := s.low u
      omega
    let r := b*7^m-1-(v t).toNat
    have bound : r≤f (u+1) := by
      rw [show u+1=7^(m+1)-t by unfold u;omega]
      unfold r;omega
    have digits := below coef (by unfold r;omega : r<7^m)
    rw [show b*7^m-1-r=(v t).toNat by unfold r;omega] at digits
    have := s.next u r bound
    have exactPos : v t+(r:Int)+1=(b*7^m:Nat) := by unfold r;omega
    omega

end Classification.Seven.Rows

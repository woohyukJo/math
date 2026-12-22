import Classification.Seven.Early.Base
import Classification.Seven.After

namespace Classification.Seven.Early

private theorem before {a : Nat} (pos : 0<a) (m : Nat) :
    R.s (a*7^m-1)=R.s (a-1)+6*m := by
  have size : 0<7^m := R.pow_pos _
  have eq : (a-1)*7^m+7^m=a*7^m := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  have g : R.s (7^m-1-0)+R.s 0=6*m := R.complement m 0 size
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at g
  rw [← eq,Nat.add_sub_assoc (by omega : 1≤7^m)]
  exact (R.prefixSum (a-1) m _ (by change _<7^m;omega)).trans (by rw [g])

/-- The last digit of d−1 is six, so a split of the clock into
    elapsed and remaining portions creates no carry at any digit. -/
private theorem reflect {d t m : Nat} (hd : d=7 ∨ d=14) (lt : t<d*7^m) :
    R.s (d*7^m-1-t)+R.s t=R.s (d*7^m-1) := by
  let q := t/7^m
  let r := t%7^m
  have pos : 0<7^m := R.pow_pos _
  have small : q<d := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have rem : r<7^m := Nat.mod_lt _ pos
  have eq : q*7^m+r=t := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have total : (d-1-q)*7^m+q*7^m+7^m=d*7^m := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (d-1-q+q).succ=d by omega]
  have lo : R.s t=R.s q+R.s r := by rw [← eq];exact R.prefixSum q m r rem
  have hi : R.s (d*7^m-1-t)=R.s (d-1-q)+R.s (7^m-1-r) := by
    rw [show d*7^m-1-t=(d-1-q)*7^m+(7^m-1-r) by omega]
    exact R.prefixSum _ m _ (by change _<7^m;omega)
  have : R.s (7^m-1-r)+R.s r=6*m := R.complement m r rem
  have lead : R.s (d-1-q)+R.s q=R.s (d-1) := by
    have split (z : Nat) (lt : z<14) : R.s z=z/7+z%7 := by
      have g : R.s z=R.s (z/7)+z%7 := R.s_div _
      rw [R.small (z/7) (by change z/7<7;omega)] at g
      exact g
    have upper : d-1<14 := by omega
    rw [split (d-1-q) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) upper),
      split q (Nat.lt_of_lt_of_le small (by omega)),split (d-1) upper]
    omega
  rw [hi,lo,before (by omega : 0<d)];omega

private theorem capRoom {m : Nat} (hm : 3≤m) : cap (m+2)<7^m := by
  by_cases tiny : m=3
  · subst m;decide
  have big : 2401≤7^m := R.pow_mono (by omega : 4≤m)
  by_cases small : m+2≤60
  · unfold cap;repeat' first | omega | split
  have : 300*m+600<7^m := Reverse.growth R m (by omega)
  unfold cap;repeat' first | omega | split

/-- The order-(m+2) reverse ceiling is smaller than one position
    block. Its entry allowance covers all three pairs of prefixes. -/
theorem retain {m d q i x : Nat} (hm : 3≤m)
    (cases : (d=7 ∧ q=11) ∨ (d=14 ∧ q=24) ∨ (d=7 ∧ q=17))
    (hi : i≤d*7^m) (hit : q*7^m≤x) :
    ∃ y, (q-1)*7^m≤y ∧ Path 3 i x (d*7^m) y := by
  obtain ⟨f,g⟩ := Seven.control (by omega : 2≤m+2)
  have room := capRoom hm
  have size := Nat.le_mul_of_pos_left (7^m) (by omega : 0<q)
  have digits : R.s (d*7^m-1)≤6*m+7 ∧ R.s (d*7^m-1)=R.s (q*7^m-1)+2 := by
    rw [before (by omega : 0<d),before (by omega : 0<q),
      digEq (d-1) (by omega),digEq (q-1) (by omega)]
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [dig] <;> omega
  suffices go : ∀ n t v, t+n=d*7^m → q*7^m≤v+1+f n →
      ∃ y, (q-1)*7^m≤y ∧ Path 3 t v (d*7^m) y from
    go (d*7^m-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t v eq low
    rw [Nat.add_zero] at eq
    subst t
    have := g.bound 0
    exact ⟨v,by rw [Nat.sub_mul,Nat.one_mul];omega,.refl _ _⟩
  | succ n ih =>
    intro t v eq low
    have clock := reflect (by omega : d=7 ∨ d=14) (by omega : t<d*7^m)
    rw [show d*7^m-1-t=n by omega] at clock
    have enough : q*7^m+R.s t≤v+R.s v+3+1+f n := by
      by_cases top : q*7^m≤v
      · have := g.fall n;omega
      have b := R.subadd v (q*7^m-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤q*7^m-1)] at b
      have := g.stay n (q*7^m-1-v) (by omega)
      omega
    have := g.bound n
    let z := v+R.s v+3-R.s t
    have step : z+R.s t=v+R.s v+3 := by unfold z;omega
    obtain ⟨y,high,p⟩ := ih (t+1) z (by omega) (by omega)
    exact ⟨y,high,.step step p⟩

private theorem scaledHere (q m : Nat) : R.s (q*7^m)=R.s q := by
  have eq : R.s (q*7^m+0)=R.s q+R.s 0 := R.prefixSum _ _ _ (R.pow_pos _)
  simpa only [Nat.add_zero,R.s_zero] using eq

/-- The only possible lagging start is (2,0). It falls by one
    and returns above the checkpoint at the following step. -/
theorem restart {m d q j v : Nat} (hm : 3≤m)
    (cases : (d=3 ∧ q=7) ∨ (d=11 ∧ q=21) ∨ (d=4 ∧ q=14))
    (time : j≤2) (tag : Tagged 3 0 (d*7^m+j) (q*7^m+v)) :
    ∃ t w, t≤4 ∧ t≤w ∧ Path 3 (d*7^m+j) (q*7^m+v) (d*7^m+t) (q*7^m+w) := by
  by_cases ready : j≤v
  · exact ⟨j,v,by omega,ready,.refl _ _⟩
  let I := d*7^m
  let X := q*7^m
  have size : 343≤7^m := R.pow_mono hm
  have big : 7^m≤X := Nat.le_mul_of_pos_left _ (by omega)
  have price : 3+R.s X=1+R.s I := by
    unfold I X
    rw [scaledHere,scaledHere,digEq q (by omega),digEq d (by omega)]
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have label := tagLift price tag
  unfold Tagged phase at label
  have lag : j=2 ∧ v=0 := by omega
  obtain ⟨rfl,rfl⟩ := lag
  have cost (u : Nat) (hu : u≤3) : R.s (I+u)=R.s I+u := by
    rw [rightDigits (m:=m) (Nat.dvd_mul_left _ d) (by omega : u<7^m),
      R.small u (by change u<7;omega)]
  have gain : R.s I+5≤R.s (X-1) := by
    unfold I X
    rw [scaledHere,before (by omega : 0<q),digEq d (by omega),digEq (q-1) (by omega)]
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [dig] <;> omega
  let w := R.s (X-1)-R.s I-1
  have first : X-1+R.s (I+2)=X+R.s X+3 := by rw [cost 2 (by decide)];omega
  have next : X+w+R.s (I+3)=X-1+R.s (X-1)+3 := by
    rw [cost 3 (by decide)];unfold w;omega
  rw [Nat.add_zero]
  exact ⟨4,w,by decide,by unfold w;omega,.step first (.step next (.refl _ _))⟩

end Classification.Seven.Early

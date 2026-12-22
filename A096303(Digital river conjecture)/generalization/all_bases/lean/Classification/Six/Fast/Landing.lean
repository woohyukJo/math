import Classification.Six.Front

namespace Classification.Six.Fast
open Clock

variable {h l i j n z x y : Nat} {w v : Int}

private theorem hop (hh : 22≤h) (lo : -((5*h:Nat):Int)≤w) (hi : w≤25)
    (time : i+1=j) (next : trial R h 4 i w=v) :
    R.Reaches (6^h-5*h-4) (pos R h i w) (pos R h j v) := by
  have room : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have valid : Valid R h w := by
    change -((6^h:Nat):Int)≤w ∧ w<((6^h:Nat):Int)
    omega
  refine ⟨1,?_⟩
  rw [← time,← next]
  exact Clock.step R (by change 5*h+4≤6^h;omega) valid i

/-- The negative branch uses a fixed three-digit suffix because
    the distance is z-5h and 5h=5·6^l+55. -/
private theorem deficit (shape : h=6^l+11) (hl : 3≤l) (small : z≤25) :
    R.s (-1-((z:Int)-(5*h:Nat))).toNat=5+dig (54-z) := by
  have room : 216≤6^l := R.pow_mono hl
  have d : R.s (5*6^l+(54-z))=R.s 5+R.s (54-z) :=
    R.prefixSum 5 l _ (by change _<6^l;omega)
  rw [show (-1-((z:Int)-(5*h:Nat))).toNat=5*6^l+(54-z) by omega,
    d,R.small 5 (by decide),digEq (54-z) (by omega)]

private theorem previousDigit (hh : 22≤h) (lim : n≤13) :
    R.s (6^(h-1)-(n+1))+dig n=5*(h-1) := by
  have room : 36≤6^(h-1) := R.pow_mono (by omega : 2≤h-1)
  rw [show 6^(h-1)-(n+1)=6^(h-1)-1-n by omega,← digEq n (by omega)]
  exact R.complement _ _ (by change n<6^(h-1);omega)

/-- At row Q-(n+1), store only z from the negative distance z-5h.
    The last step uses the digit sum of Q itself. -/
private def tailTest : Nat → Nat → Nat → Bool
  | 0,z,y => decide (z≤25) && decide (y+5+dig (54-z)=z+3)
  | n+1,z,y =>
    let credit := z+4+dig n
    decide (z≤25) && decide (dig (54-z)≤credit) &&
      tailTest n (credit-dig (54-z)) y

private theorem tailSound (hh : 22≤h) (shape : h=6^l+11) (hl : 3≤l)
    (lim : n≤12) (check : tailTest n z y=true) :
    R.Reaches (6^h-5*h-4) (pos R h (6^(h-1)-(n+1)) ((z:Int)-(5*h:Nat)))
      (pos R h (6^(h-1)) y) := by
  have room : 36≤6^(h-1) := R.pow_mono (by omega : 2≤h-1)
  induction n generalizing z with
  | zero =>
    simp only [tailTest,Bool.and_eq_true,decide_eq_true_eq] at check
    apply hop hh (by omega) (by omega) (by omega)
    rw [trial,if_neg (by omega),deficit shape hl check.1,
      show 6^(h-1)-(0+1)+1=6^(h-1) by omega,show R.s (6^(h-1))=1 from R.powSum _]
    change (z:Int)-(5*h:Nat)+(5*h:Nat)+4-((5+dig (54-z):Nat):Int)-1=y
    omega
  | succ n ih =>
    simp only [tailTest,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨small,ok⟩,more⟩ := check
    refine R.reachTrans ?_ (ih (by omega) more)
    apply hop hh (by omega) (by omega) (by omega)
    rw [trial,if_neg (by omega),deficit shape hl small,
      show 6^(h-1)-(n.succ+1)+1=6^(h-1)-(n+1) by omega]
    have := previousDigit hh (by omega : n≤13)
    change (z:Int)-(5*h:Nat)+(5*h:Nat)+4-((5+dig (54-z):Nat):Int)-
      R.s (6^(h-1)-(n+1))=_
    omega

private theorem enter (hh : 22≤h) (shape : h=6^l+11) (hl : 3≤l)
    (lim : n≤12) (low : x≤6) (init : z=x+dig x+9+dig (n+1))
    (test : tailTest n z y=true) :
    R.Reaches (6^h-5*h-4) (pos R h (6^(h-1)-(n+2)) x) (pos R h (6^(h-1)) y) := by
  have room : 36≤6^(h-1) := R.pow_mono (by omega : 2≤h-1)
  refine R.reachTrans ?_ (tailSound hh shape hl lim test)
  apply hop hh (by omega) (by omega) (by omega)
  rw [trial,if_pos (by omega),Int.toNat_ofNat,digEq x (by omega)]
  have d := previousDigit hh (by omega : n+1≤13)
  rw [show n+1+1=n+2 by omega] at d
  omega

theorem land {h l : Nat} (hh : 22≤h) (shape : h=6^l+11) (hl : 3≤l) :
    R.Reaches (6^h-5*h-4) (pos R h (6^(h-1)-14) 0) (pos R h (6^(h-1)) 7) ∧
    R.Reaches (6^h-5*h-4) (pos R h (6^(h-1)-6) 6) (pos R h (6^(h-1)) 9) := by
  constructor
  · exact enter (n:=12) (x:=0) (z:=12) (y:=7) hh shape hl (by decide)
      (by decide) (by decide) (by decide +kernel)
  exact enter (n:=4) (x:=6) (z:=21) (y:=9) hh shape hl (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem reland {h l : Nat} (hh : 22≤h) (shape : h=6^l+11) (hl : 3≤l) :
    R.Reaches (6^h-5*h-4) (pos R h (2*6^(h-1)-1) 7) (pos R h (2*6^(h-1)+1) 11) := by
  let Q := 6^(h-1)
  have room : 36≤Q := R.pow_mono (by omega : 2≤h-1)
  have before : R.s (2*Q-1)=1+5*(h-1) := by
    have a : R.s (1*Q+(Q-1))=R.s 1+R.s (Q-1) :=
      R.prefixSum 1 (h-1) _ (by change _<Q;omega)
    have b : R.s (Q-1-0)+R.s 0=5*(h-1) := R.complement (h-1) 0 (by change 0<Q;omega)
    rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at b
    rw [show 2*Q-1=1*Q+(Q-1) by omega,a,R.small 1 (by decide),b]
  have after : R.s (2*Q+1)=3 := by
    have d : R.s (2*Q+1)=R.s 2+R.s 1 := R.prefixSum 2 (h-1) 1 (by change 1<Q;omega)
    rw [d,R.small 1 (by decide),R.small 2 (by decide)]
  refine R.reachTrans (y:=pos R h (2*Q) (17-(5*h:Nat))) ?_ ?_
  · apply hop hh (by omega) (by omega) (by change 2*Q-1+1=2*Q;omega)
    rw [trial,if_pos (by decide),before,show R.s (7:Int).toNat=2 by rw [digEq _ (by decide)];rfl]
    omega
  apply hop hh (by omega) (by omega) rfl
  have d := deficit shape hl (by decide : 17≤25)
  rw [show dig (54-17)=2 by decide] at d
  change R.s (-1-((17:Int)-(5*h:Nat))).toNat=7 at d
  rw [trial,if_neg (by omega),after]
  change (17:Int)-(5*h:Nat)+(5*h:Nat)+4-R.s (-1-((17:Int)-(5*h:Nat))).toNat-3=11
  omega

end Classification.Six.Fast

import Classification.Decimal.Word

namespace Classification.Decimal.Window

def point (h i x : Nat) :=
  Clock.pos D h (10^h-10000+i) ((10^h-20000+x:Nat):Int)

variable {h i x : Nat}

/-- The last 10000-clock window has four free decimal digits. -/
private theorem clockSum (room : 20000≤10^h) (hi : i<10000) :
    D.s (10^h-10000+i)+36=9*h+dig i := by
  have whole : D.s (10^h-1-(9999-i))+D.s (9999-i)=9*h :=
    D.complement h _ (by change _<10^h;omega)
  have low : D.s (9999-i)+D.s i=36 := D.complement 4 i hi
  rw [show 10^h-1-(9999-i)=10^h-10000+i by omega] at whole
  rw [← digEq i (by omega)]
  omega

/-- Below the clock origin the position prefix loses a further unit. -/
private theorem below (room : 20000≤10^h) (hx : x<10000) :
    D.s (10^h-20000+x)+1+dig (9999-x)=9*h := by
  let y := 10000+(9999-x)
  have whole : D.s (10^h-1-y)+D.s y=9*h :=
    D.complement h _ (by change y<10^h;unfold y;omega)
  have part : D.s y=D.s 1+D.s (9999-x) :=
    D.prefixSum 1 4 _ (by change _<10000;omega)
  rw [part,D.small 1 D.nontriv,digEq (9999-x) (by omega),
    show 10^h-1-y=10^h-20000+x by unfold y;omega] at whole
  omega

theorem localStep (room : 20000≤10^h) (fit : 9*h+2≤10^h)
    (hi : i<10000) (hx : x<20000) (ok : cost i x≤credit x) :
    D.T (Clock.drift D h 2) (point h i x)=point h (i+1) (credit x-cost i x) := by
  have v : Clock.Valid D h ((10^h-20000+x:Nat):Int) := by
    change -((10^h:Nat):Int)≤_ ∧ _<((10^h:Nat):Int)
    omega
  have time := clockSum room hi
  rw [point,Clock.step D fit v,point,← Nat.add_assoc (10^h-10000)]
  congr 1
  rw [Clock.trial,if_pos (by omega),Int.toNat_ofNat]
  unfold credit cost at *
  by_cases small : x<10000
  · have b := below room small
    simp only [if_pos small] at *
    omega
  have b := clockSum (i:=x-10000) room (by omega)
  rw [show 10^h-10000+(x-10000)=10^h-20000+x by omega] at b
  simp only [if_neg small] at *
  omega

theorem endEq {t w : Nat} (room : 20000≤10^h) (hi : i+t=10000)
    (hx : x=20000+w) : point h i x=Terminal.mark D h t w := by
  unfold point Clock.pos Terminal.mark
  change (((((10^h-10000+i+1)*10^h:Nat):Int)-1-((10^h-20000+x:Nat):Int)).toNat)=
    (10^h-t)*10^h-1-w
  rw [Nat.succ_mul (10^h-10000+i),show 10^h-10000+i=10^h-t by omega]
  omega

end Classification.Decimal.Window

import Classification.Octal
import Classification.OctalWord

namespace Classification.Octal.Window
variable {p : Data} {s : Scale p} {h i x a u : Nat}

def point (h i x : Nat) :=
  Clock.pos O h (8^h-8192+i) ((8^h-12288+x:Nat):Int)

/-- Subtract the sum of the complement from the all-sevens word.
    The block prefix is one unit lighter on the left of P-8192. -/
theorem part {q : Nat} (room : 12288≤8^h) (hq : q≤2) (hx : x<4096) :
    O.s (8^h-(q+1)*4096+x)+28+q=7*h+dig x := by
  let y := q*4096+(4096-1-x)
  have sm : y<8^h := by unfold y;omega
  have full : O.s (8^h-1-y)+O.s y=7*h := O.complement h y sm
  have low : O.s (4096-1-x)+O.s x=28 := O.complement 4 x hx
  have cut : O.s y=O.s q+O.s (4096-1-x) :=
    O.prefixSum q 4 _ (by change _<4096;omega)
  rw [cut,show O.s q=q from O.small q (by change q<8;omega),
    show 8^h-1-y=8^h-(q+1)*4096+x by unfold y;omega] at full
  rw [← digEq x (by omega)]
  omega

theorem clockSum (room : 12288≤8^h) (hi : i<8192) :
    O.s (8^h-8192+i)+29=7*h+dig i := by
  by_cases small : i<4096
  · have eq := part (q:=1) room (by decide) small
    rw [show (1+1)*4096=8192 by decide] at eq
    omega
  have b := part (q:=0) (x:=i-4096) room (by decide) (by omega)
  rw [show 8^h-(0+1)*4096+(i-4096)=8^h-8192+i by omega] at b
  have cut : O.s (1*4096+(i-4096))=O.s 1+O.s (i-4096) :=
    O.prefixSum 1 4 _ (by change _<4096;omega)
  rw [show 1*4096+(i-4096)=i by omega,show O.s 1=1 from O.small 1 O.nontriv,
      digEq i (by omega),digEq (i-4096) (by omega)] at cut
  omega

theorem localStep (room : 12288≤8^h) (fit : 7*h+a≤8^h)
    (hi : i<8192) (hx : x<12288) (ok : cost i x≤credit a x) :
    O.T (Clock.drift O h a) (point h i x)=point h (i+1) (credit a x-cost i x) := by
  have v : Clock.Valid O h ((8^h-12288+x:Nat):Int) := by
    unfold Clock.Valid
    change -((8^h:Nat):Int)≤_ ∧ _<((8^h:Nat):Int)
    omega
  have time := clockSum room hi
  rw [point,Clock.step O fit v,point,← Nat.add_assoc (8^h-8192)]
  congr 1
  rw [Clock.trial,if_pos (by omega),Int.toNat_ofNat]
  unfold credit cost at *
  by_cases small : x<4096
  · have b := part (q:=2) room (by decide) small
    rw [show (2+1)*4096=12288 by decide] at b
    simp only [if_pos small] at *
    omega
  have b := clockSum (i:=x-4096) room (by omega)
  rw [show 8^h-8192+(x-4096)=8^h-12288+x by omega] at b
  simp only [if_neg small] at *
  omega

theorem endEq {t w : Nat} (room : 12288≤8^h) (hi : i+t=8192)
    (hx : x=12288+w) : point h i x=Terminal.mark O h t w := by
  unfold point Clock.pos Terminal.mark
  change (((((8^h-8192+i+1)*8^h:Nat):Int)-1-((8^h-12288+x:Nat):Int)).toNat)=
    (8^h-t)*8^h-1-w
  rw [Nat.succ_mul (8^h-8192+i),show 8^h-8192+i=8^h-t by omega]
  omega

def deficit (h r : Nat) := (8^h-8192)*8^h+(8192+r)

theorem physical (P i w y : Nat) (e : w+1+y=P) :
    ((((i+1)*P:Nat):Int)-1-(w:Int)).toNat=i*P+y := by
  rw [Nat.succ_mul i];omega

private theorem sumEq (P U V M r : Nat) (h : M+1+U=V) (a : V≤P) (b : r≤M) :
    P-V+(M-r)+1+(U+r)=P := by omega

private theorem deficitAux (h U V M r : Nat) (s : M+1+U=V) (a : V≤8^h) (b : r≤M) :
    Clock.pos O h (8^h-U+0) ((8^h-V+(M-r):Nat):Int)=(8^h-U)*8^h+(U+r) := by
  exact physical (8^h) (8^h-U) (8^h-V+(M-r)) (U+r) (sumEq _ _ _ _ _ s a b)

theorem deficitPoint {r : Nat} (room : 12288≤8^h) (hr : r<106) :
    point h 0 (4095-r)=deficit h r :=
  deficitAux h 8192 12288 4095 r (by decide) room (Nat.le_trans (Nat.le_of_lt hr) (by decide))

theorem residueDeficit (fit : 7*h+a≤8^h) (room : 12288≤8^h) (r : Nat) :
    (deficit h r+Clock.drift O h a)%7=(r+2+7*h+7*a-a)%7 := by
  have t := power h
  have m := Nat.mul_mod (8^h-8192) (8^h) 7
  rw [t,Nat.mul_one,Nat.mod_mod] at m
  unfold deficit
  change ((8^h-8192)*8^h+(8192+r)+(8^h-7*h-a))%7=_
  rw [Nat.add_assoc,← Nat.mod_add_mod,m,Nat.mod_add_mod]
  omega


end Classification.Octal.Window

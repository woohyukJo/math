import Classification.General.PreExtractBand

/-! Complement the remaining time digit field and remove the signed position pivot. This gives both the chronological step and the normalized phase of each word. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

namespace Scale
variable (a : Scale b l h d g M L) (w : Pattern b d e v)
include a w

theorem move (path : Trace b h g e M allow z) (q5 : q≤5) (small : i<b^(l+1)) :
    (word b l h d v z q (i+1):Int)=update b l d g q L i (word b l h d v z q i) := by
  have hb := a.base
  have := a.low
  have := a.cap
  have inside := a.inside w q5 (Nat.le_of_lt small)
  have step := path.move _ (by omega : b^(h-1)-h*h≤origin b l h v q+i) inside.2.1
  have before := (a.read w path q5 (Nat.le_of_lt small)).1
  have after := (a.read w path q5 (i:=i+1) small).1
  rw [← Nat.add_assoc] at after
  have price := a.clock_price w q5 small
  have balance : L+(b-1)*h=(b-1)*(l+1)+(b-d)+pivot b l d := a.balance
  unfold update
  split
  · rename_i low
    have neg : z (origin b l h v q+i)<0 := by omega
    have digit := PreResetInner.complement (a:=b-d) (l:=l+1)
      (by omega : 2≤b) (by omega) (show word b l h d v z q i<(b-d)*b^(l+1) from low)
    change digits b (pivot b l d-1-word b l h d v z q i)+_= _ at digit
    rw [PreResetInner.step,if_neg (Int.not_le.mpr neg),
      show (-1-z (origin b l h v q+i)).toNat=pivot b l d-1-word b l h d v z q i by omega] at step
    unfold Chart.positive;omega
  next high =>
    have pos : 0≤z (origin b l h v q+i) := by omega
    rw [PreResetInner.step,if_pos pos,
      show (z (origin b l h v q+i)).toNat=word b l h d v z q i-pivot b l d by omega,
      Chart.positive] at step
    unfold Chart.positive;omega

theorem next_word (q5 : q<5) :
    word b l h d v z q 0=word b l h d v z (q+1) (b^(l+1)) := by
  rw [word,word,Nat.add_zero,a.next w q5]

theorem tag (path : Trace b h g e M allow z) (q5 : q≤5) (small : i≤b^(l+1)) :
    Chart.phase (g+q:Nat) ⟨i,word b l h d v z q i⟩%↑(b-1)=
      Chart.phase (PreResetInner.coeff b g e) ⟨origin b l h v q+i,z (origin b l h v q+i)⟩%↑(b-1) := by
  have hb : 2≤b := by have := a.base;omega
  have eq := (a.read w path q5 small).1
  have price := a.clock_price w q5 (i:=0) (Nat.pow_pos (by omega))
  rw [Nat.add_zero (origin b l h v q),digits_zero] at price
  have time : (↑(b-1:Nat):Int) ∣ (↑(origin b l h v q):Int)-↑(digits b (origin b l h v q)) := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,digits_mod hb]
  have turn := Sync.mul_mod hb (b-d) (l+1)
  have zed : (↑(b-1:Nat):Int) ∣ ↑((b-1)*h:Nat)-↑((b-1)*(l+1):Nat) :=
    Int.dvd_sub ⟨h,Int.ofNat_mul _ _⟩ ⟨↑(l+1:Nat),Int.ofNat_mul _ _⟩
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  simp only [Chart.phase]
  rw [show (↑(word b l h d v z q i):Int)-↑i+↑(g+q:Nat)-1-
        (z (origin b l h v q+i)-↑(origin b l h v q+i:Nat)+PreResetInner.coeff b g e-1)=
      (↑(origin b l h v q)-↑(digits b (origin b l h v q)))+
        (↑(pivot b l d)-↑(b-d:Nat))+(↑((b-1)*h:Nat)-↑((b-1)*(l+1):Nat)) by omega]
  exact Int.dvd_add (Int.dvd_add time turn) zed
end Scale

end Classification.General.PreFast.Extract

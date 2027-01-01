import Classification.General.PreExtractPhase

/-! Two traces of one terminal phase give aligned comparison words for every selected prefix. Agreement anywhere determines the original endpoint. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

namespace Scale
variable (a : Scale b l h d g M L) (w : Pattern b d e v)
include a w

theorem phase (path : Trace b h g e M allow z) (ph : At b h g e z p) (q5 : q≤5) :
    PortionPhase b (g+q:Nat) 0 (b^(l+1)) (word b l h d v z q)
      ((2:Int)^(origin b l h v q)*p) := by
  intro i _ small
  obtain ⟨left,right,_⟩ := a.inside w q5 small
  have norm := ph _ (by omega : b^(h-1)-h*h≤origin b l h v q+i) (by omega)
  unfold Chart.Normal at norm ⊢
  rw [a.tag w path q5 small,norm]
  dsimp only
  rw [← Int.mul_assoc,← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,
    ← Int.natCast_pow,← Int.ofNat_mul,← Nat.pow_add,Nat.add_comm i]

omit a w in
theorem turn (rot : Rotates (b^(l+1)) allow) (ok : allow p) :
    allow ((2:Int)^(origin b l h v q)*p) :=
  rot _ (Nat.dvd_mul_left _ _) _ ok

theorem six (path : Trace b h g e M allow z) (r : Setup b l g allow)
    (rot : Rotates (b^(l+1)) allow) (ok : allow p) (ph : At b h g e z p) :
    Six b l d g L allow (word b l h d v z) :=
  ⟨r,a.error.2,fun _ q5 => ⟨fun _ hi => a.move w path q5 hi,
      _,turn rot ok,a.phase w path ph q5⟩,
    fun _ q5 _ small => (a.read w path q5 small).2,fun _ lt => a.next_word w lt⟩

theorem terminal (path : Trace b h g e M allow z) (ph : At b h g e z p)
    (endAt : PreTag.roll b (b^(h-1)) p=π%↑(b-1)) :
    tagged b l g v π (word b l h d v z) := by
  have norm := (a.phase w path ph (Nat.le_refl 5)) _ (Nat.zero_le _) (Nat.le_refl _)
  have time := a.clock w (Nat.le_refl 5)
  rw [Nat.sub_self,Nat.sub_zero,Nat.succ_mul] at time
  unfold tagged
  have eq : Chart.phase (g+5:Nat) ⟨b^(l+1),word b l h d v z 5 (b^(l+1))⟩%↑(b-1) =
      PreTag.roll b (b^(l+1)) (PreTag.roll b (origin b l h v 5) p)%↑(b-1) := by
    rw [PreTag.roll,PreTag.roll,Int.emod_emod,Int.mul_emod _ (_%_),
      Int.emod_emod,← Int.mul_emod]
    exact norm
  rw [PreTag.roll_congr eq,PreTag.roll_add,PreTag.roll_add,
    show v*b^(l+1)+b^(l+1)+origin b l h v 5=b^(h-1) by omega]
  exact endAt

theorem pair (one : Trace b h g e M allow z) (two : Trace b h g e M allow y)
    (r : Setup b l g allow) (rot : Rotates (b^(l+1)) allow) (ok : allow p)
    (first : At b h g e z p) (second : At b h g e y p)
    (endAt : PreTag.roll b (b^(h-1)) p=π%↑(b-1)) :
    Pair b l d g L v allow π (word b l h d v z) (word b l h d v y) :=
  ⟨a.six w one r rot ok first,a.six w two r rot ok second,
    fun _ hq => ⟨_,turn rot ok,a.phase w one first hq,a.phase w two second hq⟩,
    a.terminal w one first endAt,a.terminal w two second endAt⟩

theorem follow (one : Trace b h g e M allow z) (two : Trace b h g e M allow y)
    (hit : Sync.Meet b l (word b l h d v z) (word b l h d v y)) :
    z (b^(h-1))=y (b^(h-1)) := by
  obtain ⟨i,small,t,lt,same⟩ := hit
  have eq := (a.read w one small lt).1
  rw [same,(a.read w two small lt).1] at eq
  have same' := Int.add_left_cancel eq.symm
  obtain ⟨l',r,_⟩ := a.inside w small lt
  let s := origin b l h v i+t
  have low : b^(h-1)-h*h≤s := by unfold s;omega
  have endAt : s+(b^(h-1)-s)=b^(h-1) := Nat.add_sub_of_le (Nat.le_of_lt r)
  have p1 := one.continue low (Nat.le_of_eq endAt)
  have p2 := two.continue low (Nat.le_of_eq endAt)
  change z s=y s at same'
  rw [same',endAt] at p1
  rw [endAt] at p2
  exact p1.symm.trans p2
end Scale

end Classification.General.PreFast.Extract

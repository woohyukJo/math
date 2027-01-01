import Classification.General.PreFamilyPhase

/-! The common four-word comparison with uniform bounds at every input and a prescribed final tag. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

structure Series (b h d g L : Nat) (allow : Int → Prop) (π : Int) (f : Nat → Nat → Nat) : Prop where
  base : 128≤b
  digit : 1≤d
  cap : d<b
  price : g≤b
  long : 8≤h
  upper : L≤b^h
  lower : 4*b*(b^h-L)≤b^h
  residue : L%(b-1)=(2*(b-d))%(b-1)
  word : ∀ q≤3, Word b h d g (d+q) L allow (f q)
  size : ∀ q≤3, ∀ i≤b^(h+1), L≤2*f q i ∧ f q i≤pivot b h d+bill b h
  next : ∀ q<3, f q 0=f (q+1) (b^(h+1))
  tag : Chart.phase (g+(d+0):Nat) ⟨b^(h+1),f 0 (b^(h+1))⟩%↑(b-1)=π%↑(b-1)

theorem Room.residue (a : Room b h d g C V) (ord : Orders b (centre b h d) V k) :
    floor b h d k%(b-1)=(2*(b-d))%(b-1) := by
  have hb := a.base
  have eq := congrArg (fun v => v%(b-1)) (a.balance ord).1
  dsimp only at eq
  rw [Nat.add_mul_mod_self_left,Nat.add_assoc,Nat.add_comm ((b-1)*h),
    Nat.add_mul_mod_self_left,← Nat.add_mod_mod,pivot,
    ← digits_mod (by omega : 2≤b) ((b-d)*b^(h+1)),digits_shift (by omega),
    digits_mod (by omega),Nat.add_mod_mod] at eq
  rw [Nat.two_mul];exact eq

theorem Sheet.series (z : Sheet b h d g C V k x)
    (deep : 8≤h) (f : Final b g allow π k lo x) (rot : Rotates (b^(h+1)) allow) :
    Series b h d g (floor b h d k) allow π (block b h d k x) := by
  have a := z.room
  have size := a.balance z.ord
  refine ⟨a.base,a.digit,a.top,a.small,deep,size.2.1,size.2.2.2,a.residue z.ord,
    fun _ h => z.word h f rot,fun _ h _ g => (z.inside h g).2.2.2,?_,z.final f⟩
  intro q hq
  have one := (a.origin z.ord (by omega : q≤3)).1
  have next := (a.origin z.ord (by omega : q+1≤3)).1
  rw [Nat.succ_mul (q+1)] at next
  rw [block,block,show start b h k q+0=start b h k (q+1)+b^(h+1) by omega]

end Sync

end Classification.General.PreFast

import Classification.General.PreWrapTrace
import Classification.General.PreNetScales

/-! There are two independent requirements at a selected height. One concerns the last reset. The other concerns only the signed trajectory in the final subcell. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def EndsLate (b h d g : Nat) (allow : Int → Prop) (π : Int) :=
  ∀ {L f}, Series b h d g L allow π f → ∃ s, Late b h d (f 0) s

def Unison (b h d g M : Nat) (allow : Int → Prop) (π : Int) :=
  ∀ {z y}, PreResetInner.Trace b h g (b-1-d) M allow z →
    PreResetInner.Trace b h g (b-1-d) M allow y →
    finalTag b h g d π z → finalTag b h g d π y → z (b^(h-1))=y (b^(h-1))

theorem Ready.agree (r : Ready b h g K A allow) (digit : delay b d<b)
    (outer : EndsLate b h d g allow π) (inner : Unison b h d g (cost b K) allow π) :
    Agree b h d g (cost b K) allow π := by
  intro L f z
  obtain ⟨s,late⟩ := outer z
  obtain ⟨trace,bounds⟩ := z.trace r digit late
  have bound := bounds _ (Nat.le_refl _)
  rw [local_end r.room] at bound
  have hb := z.base
  have scale : (b-1)*h+h/1000≤cost b K*h := by
    have := Nat.mul_le_mul_right h (Nat.sub_le b 1)
    have := Nat.le_mul_of_pos_left h (by omega : 0<b)
    have large := Nat.le_mul_of_pos_left (10*b) (by omega : 0<K+1)
    have w := Nat.mul_le_mul_right h large
    rw [Nat.mul_assoc] at w
    unfold cost;omega
  dsimp only
  rw [Nat.mul_succ (cost b K) h]
  refine ⟨by omega,by omega,?_⟩
  intro S u y
  obtain ⟨j,last⟩ := outer y
  have eq := inner trace (y.trace r digit last).1 (z.finalTag r.room) (y.finalTag r.room)
  rw [local_end r.room,local_end r.room] at eq
  omega

def Select (b g M : Nat) (allow : Int → Prop) :=
  ∀ B : Nat, ∃ N, ∀ n≥N, ∀ π, allow π → ∃ h d,
    n+3≤h ∧ B*(h+1)≤b^n ∧ 1≤d ∧ delay b d<b ∧
    EndsLate b h d g allow π ∧ Unison b h d g M allow π

theorem choice (hb : 128≤b) (price : g≤b)
    (prep : ∃ H, ∀ h≥H, Ready b h g K A allow)
    (get : Select b g (cost b K) allow) : Choices b g allow := by
  obtain ⟨H,valid⟩ := prep
  obtain ⟨N,select⟩ := get (cost b K+8*b)
  refine ⟨cost b K,b^(N+H+8),?_⟩
  intro V large π ok
  obtain ⟨n,hn,lv,uv⟩ := PreNearby.Spread.Model.bracket (by omega : 2≤b) large
  obtain ⟨h,d,deep,space,pos,digit,outer,inner⟩ := select n (by omega) π ok
  have left : cost b K*(h+1)+4*(b*(h+2))≤V := by
    rw [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_succ b h] at space
    rw [Nat.mul_add b h 2,Nat.mul_two];omega
  have right : 20*b*V≤b^h := by
    have w := Nat.mul_le_mul (Nat.mul_le_mul_right b (by omega : 20≤b)) (Nat.le_of_lt uv)
    rw [← Nat.pow_two,← Nat.pow_add] at w
    exact Nat.le_trans w (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨h,d,by omega,⟨hb,pos,by unfold delay at digit;omega,price,left,right⟩,
    (valid h (by omega)).agree digit outer inner⟩

end Classification.General.PreFast.Sync

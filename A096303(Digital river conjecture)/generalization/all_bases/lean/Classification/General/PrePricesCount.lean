import Classification.General.PrePricesPlan

/-! Integer counts on a closed interval of heights. Each endpoint rounding costs at most one step of the progression. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n q t u K W B J i d m j e k l C H D M V A : Nat}
open PreNearby.Spread
variable {R : Row} {x : Choice} {P Q : Nat → Prop}

theorem disjoint (h : ∀ i, P i → Q i → False) (n : Nat) :
    count (fun i => P i ∨ Q i) n=count P n+count Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count,ih]
    have step : bit (P n ∨ Q n)=bit (P n)+bit (Q n) := by
      by_cases hp : P n
      · have hn : ¬Q n := h n hp
        simp [bit,hp,hn]
      · have eq : (P n ∨ Q n)=Q n := propext ⟨fun p => p.resolve_left hp, .inr⟩
        rw [eq,show bit (P n)=0 by simp [bit,hp],Nat.zero_add]
    omega

theorem lower_count (pos : 0<D) (le : L≤H) (top : H<D*M) :
    H ≤ L+D*count (fun j => L≤D*j ∧ D*j≤H) M + D := by
  let i := L/D
  let k := H/D
  have il : D*i≤L := by unfold i;rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have kl : D*k≤H := by unfold k;rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have ih : L<D*(i+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have kh : H<D*(k+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have line := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt kl top)
  have before := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.le_trans il le) kh))
  have small : count (fun j => j<k+1) M ≤
      count (fun j => j<i+1) M + count (fun j => L≤D*j ∧ D*j≤H) M := by
    apply Nat.le_trans _ (count_union _ _ M)
    apply mono
    intro j _ hj
    by_cases l : j<i+1
    · exact .inl l
    exact .inr ⟨Nat.le_trans (Nat.le_of_lt ih) (Nat.mul_le_mul_left _ (by omega)),
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) kl⟩
  rw [front,front] at small
  have step := Nat.mul_le_mul_left D
    (by omega : k≤i+count (fun j => L≤D*j ∧ D*j≤H) M)
  rw [Nat.mul_add] at step
  rw [Nat.mul_succ] at kh
  omega

def centre (b l d : Nat) := (b-1)*(l+1)+(b-d)+(b-d)*b^(l+1)
def range (b l d u v h : Nat) :=
  ∃ L, L+(b-1)*h=centre b l d ∧ u*b^l≤L ∧ L≤v*b^l

theorem count_range (hb : 128≤b) (head : b^(l+1)≤centre b l d)
    (top : centre b l d<(b-1)*b^(l+1)) (fit : u≤v) (last : v≤b) :
    (v-u)*b^l ≤ (b-1)*count (range b l d u v) (b^(l+1))+(b-1) := by
  let C := centre b l d
  have low := Nat.mul_le_mul_right (b^l) fit
  have high := Nat.mul_le_mul_right (b^l) last
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at high
  have le : C-v*b^l≤C-u*b^l := by omega
  have a := lower_count (by omega : 0<b-1) le
    (Nat.lt_of_le_of_lt (Nat.sub_le C _) top)
  have big := Nat.mul_le_mul_left (b-1) (mono (n:=b^(l+1))
    (P:=fun j => C-v*b^l≤(b-1)*j ∧ (b-1)*j≤C-u*b^l)
    (Q:=range b l d u v) (fun j _ r => by
      refine ⟨C-(b-1)*j,?_,?_,?_⟩ <;> unfold C at * <;> omega))
  rw [Nat.sub_mul]
  change b^(l+1)≤C at head
  omega

end Classification.General.PreFast.Prices

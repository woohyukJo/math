import Classification.General.BarrierSpeed

/-!
A speed b^3 barrier for the short, high-coefficient intervals used
to remove a delay. Space is unchanged. Expanding the clock by b^2
preserves its digit sum, so the ordinary high-carry repair applies
on the original clock.
-/
namespace Classification.General.PreInner.Stride

open Barrier Reverse

variable {b B i k T q h S L : Nat} {x : Nat → Int}

def Ready (b : Nat) (x : Nat → Int) (i : Nat) : Prop :=
  ↑(b^3*i : Nat) ≤ x i + 4*↑(b^3 : Nat)

def debt (b T : Nat) (x : Nat → Int) (t : Nat) : Int :=
  ↑(b^3*T : Nat)-1-x t

theorem scale (b i : Nat) : b*(i*b^2) = b^3*i := by
  rw [Nat.mul_comm i, ← Nat.mul_assoc, ← Nat.pow_succ']

theorem sizes (hb : 11 ≤ b) : 4*b ≤ b^3 ∧ 4*b^3 < b^4 := by
  have big := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)
  rw [Nat.pow_two] at big
  have := Nat.mul_le_mul_right b hb
  refine ⟨by omega, ?_⟩
  rw [Nat.pow_succ' (m := b) (n := 3)]
  exact Nat.mul_lt_mul_of_pos_right (by omega : 4 < b) (Nat.pow_pos (by omega : 0 < b))

theorem lift_carry (carry : Carry b k T) : ∃ u, T = u*b^2 := by
  obtain ⟨p,_,_,h⟩ := carry.prefix
  have := carry.order
  refine ⟨p*b^(k-3),?_⟩
  rw [h,Nat.mul_assoc,← Nat.pow_add,show k-3+2=k-1 by omega]

private theorem complement_lift (hb : 11 ≤ b) {u : Nat} (hu : 0 < u) :
    digits b (u-1) ≤ digits b (u*b^2-1) := by
  have pos := Nat.pow_pos (by omega : 0 < b) (n := 2)
  have e : (u-1)*b^2+b^2 = u*b^2 := by
    rw [← Nat.succ_mul,show (u-1).succ = u by omega]
  rw [show u*b^2-1 = (u-1)*b^2+(b^2-1) by omega,
    digits_prefix (by omega : 2 ≤ b) _ _ _ (by omega)]
  omega

theorem repair (carry : Carry b k (T*b^2)) (hB : margin b ≤ B)
    (steps : Lower b B S L x i) (space : T+3 ≤ L)
    (start : i < T) (span : T*b^2-i*b^2 ≤ b^(k-1)) (under : b^3*T < S)
    (loss : ↑(b^3*T : Nat)-1-x (i+1) < ↑((b-1)*k)) :
    Repair b B k (i+1) T (debt b T x) := by
  let v := debt b T x
  have hb := carry.base
  have large := carry.large
  rw [scale] at large
  have move (t) (hi : i ≤ t) (lo : t ≤ L) (low : 0 ≤ v t) (small : v t < ↑(b^k : Nat)) :
      (v t).toNat = b*(T*b^2)-1-(x t).toNat ∧ (x t).toNat < b*(T*b^2) ∧
      ((↑(x t).toNat : Int)+digits b (x t).toNat+B-digits b (t*b^2) ≤ x (t+1)) := by
    unfold v debt at low small
    have st := steps t hi lo (by omega) (by omega)
    rw [scale, digits_shift (by omega : 2 ≤ b)]
    unfold v debt
    omega
  refine ⟨hb,carry.order,hB,start,Int.le_of_lt loss,?_,?_⟩
  · intro t lo hi positive small
    obtain ⟨eq,lt,go⟩ := move t (by omega) (by omega) positive small
    have lift : 1 ≤ (T-t)*b^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have fit : (T-t)*b^2 ≤ b^(k-1) := by
      have := Nat.mul_le_mul_right (b^2) (by omega : i ≤ t)
      rw [Nat.sub_mul]
      omega
    have clock : t*b^2+(T-t)*b^2 = T*b^2 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    change v t < ↑(b^k : Nat) at small
    change 0 ≤ v t at positive
    have ch := carry.before eq lt (by omega) lift fit clock go
    rw [scale] at ch
    have le := complement_lift hb (by omega : 0 < T-t)
    rw [show T-t-1=T-1-t by omega] at le
    change v (t+1) ≤ v t + digits b (v t).toNat - ↑(b-1 : Nat) - B - digits b (T-1-t)
    change v (t+1) ≤ _ at ch
    omega
  · intro j hj positive small
    obtain ⟨eq,lt,go⟩ := move (T+j) (by omega) (by omega) positive small
    rw [Nat.add_mul T j] at go
    have order := carry.order
    have fit : j*b^2 < b^(k-1) := by
      have le := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ k-1)
      have := Nat.mul_lt_mul_of_pos_right (by omega : j < b) (Nat.pow_pos (by omega : 0 < b) (n := 2))
      rw [← Nat.pow_succ'] at this
      exact Nat.lt_of_lt_of_le this le
    change v (T+j) < ↑(b^k : Nat) at small
    change 0 ≤ v (T+j) at positive
    have ch := carry.after_of_lt eq lt (by omega) fit go
    rw [scale, digits_shift (by omega : 2 ≤ b)] at ch
    change v (T+j+1) ≤ v (T+j) + digits b (v (T+j)).toNat - ↑((b-1)*k) + 1 - B + digits b j
    change v (T+j+1) ≤ _ at ch
    omega

theorem rise (hb : 11 ≤ b) (large : 8*b^3 ≤ B) (ready : Ready b x i)
    (nonneg : 0 ≤ x i) (under : x i ≤ ↑(b^3*i : Nat))
    (step : x i + digits b (x i).toNat+B-digits b i ≤ x (i+1)) :
    ↑(b^3*(i+1) : Nat) ≤ x (i+1) := by
  have hb' : 2 ≤ b := by omega
  obtain ⟨ge,room⟩ := sizes hb
  unfold Ready at ready
  have dig := digits_add_le b (x i).toNat (b^3*i-(x i).toNat)
  rw [Nat.add_sub_of_le (by omega),Nat.mul_comm (b^3) i,digits_shift hb'] at dig
  rw [Nat.mul_comm i] at dig
  have := digits_power_bound hb' (by omega : b^3*i-(x i).toNat < b^4)
  rw [Nat.mul_succ]
  omega

theorem gap (hb : 11 ≤ b) (carry : Carry b k (T*b^2)) (hq : 1 ≤ q) (hqb : q < b)
    {y : Nat} (start : b*(T*b^2) ≤ y) (small : y < q*b^(h+3)) : T+3 ≤ q*b^h := by
  have g := carry.deadline_gap hq hqb start small
  have hk := carry.order
  have hi : 3*b^2 ≤ b^(k-1) := by
    have top := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ k-1)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ b)) (by
      rw [← Nat.pow_succ']; exact top)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < b) (n := 2))
  rw [Nat.add_mul, Nat.mul_assoc q, ← Nat.pow_add]
  rw [show h+3-1=h+2 by omega] at g
  omega

theorem advance (hb : 11 ≤ b) (large : 8*b^3 ≤ B)
    (hq : 1 ≤ q) (hqb : q < b) (early : i < q*b^h)
    (positive : 0 ≤ x i) (small : x i < ↑(q*b^(h+3) : Nat)) (ready : Ready b x i)
    (steps : Lower b B (q*b^(h+3)) (q*b^h) x i) :
    ∃ t, i < t ∧ t ≤ q*b^h ∧ 0 ≤ x t ∧ Ready b x t ∧
      ∀ r, i ≤ r → r < t → 0 ≤ x r ∧ x r < ↑(q*b^(h+3) : Nat) := by
  have ge := (sizes hb).1
  have hB : margin b ≤ B := by unfold margin; omega
  have step := steps i (Nat.le_refl _) (Nat.le_of_lt early) positive small
  by_cases next : Ready b x (i+1)
  · refine ⟨i+1,by omega,early,?_,next,?_⟩
    · by_cases big : 4 ≤ i+1
      · have := Nat.mul_le_mul_left (b^3) big
        rw [Nat.mul_comm _ 4] at this
        unfold Ready at next
        omega
      rw [digits_small (by omega : 2 ≤ b) i (by omega)] at step
      omega
    · intro t ht ht'
      rwa [show t = i by omega, and_iff_right positive]
  have above : b*(i*b^2) ≤ (x i).toNat := by
    rw [scale]
    apply Nat.le_of_not_gt
    intro h
    have := rise hb large ready positive (by omega) step
    apply next
    unfold Ready
    omega
  have scaled : (↑(x i).toNat : Int)+digits b (x i).toNat+B-digits b (i*b^2) ≤ x (i+1) := by
    rw [digits_shift (by omega : 2 ≤ b)]
    omega
  have loss : x (i+1)+4*(b : Int) < ↑(b*(i*b^2+1) : Nat)+↑(b-B+4 : Nat) := by
    rw [Nat.mul_succ, scale]
    unfold Ready at next
    rw [Nat.mul_succ] at next
    omega
  obtain ⟨k,U,carry,left,_,span,prior,_,miss⟩ := carry_of_loss hb hB above scaled loss
  obtain ⟨T,rfl⟩ := lift_carry carry
  have early' := Nat.lt_of_mul_lt_mul_right left
  have under : (x i).toNat < q*b^(h+3) := by omega
  have room := gap hb carry hq hqb prior under
  rw [scale] at prior miss
  obtain ⟨t,start,finish,restored,mid⟩ :=
    (repair carry hB steps room early' span (by omega) miss).recover
  unfold debt at restored mid
  have size := carry.large
  rw [scale] at size
  refine ⟨t,start,by omega,by omega,?_,?_⟩
  · have le := Nat.mul_le_mul_left (b^3) finish
    rw [Nat.mul_add,Nat.mul_comm _ 3] at le
    unfold Ready
    omega
  intro j low high
  rcases Nat.eq_or_lt_of_le low with eq|lt
  · rw [← eq]
    exact ⟨positive,small⟩
  have := mid j lt high
  omega

/-- A simple power target at speed b^3, with one final clock of slack. -/
theorem speed (hb : 11 ≤ b) (large : 8*b^3 ≤ B)
    (hq : 1 ≤ q) (hqb : q < b) (init : i ≤ q*b^h)
    (positive : 0 ≤ x i) (ready : Ready b x i)
    (steps : Lower b B (q*b^(h+3)) (q*b^h) x i) :
    Reaches (q*b^(h+3)) (q*b^h) x i := by
  generalize rem : q*b^h-i = n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hit : ↑(q*b^(h+3) : Nat) ≤ x i
    · exact ⟨i,Nat.le_refl _,by omega,hit,fun _ _ _ => by omega⟩
    have small := Int.lt_of_not_ge hit
    rcases Nat.eq_or_lt_of_le init with time|early
    · have id : b^3*i = q*b^(h+3) := by
        rw [time, Nat.mul_left_comm, Nat.mul_comm (b^3), ← Nat.pow_add]
      have next := rise hb large ready positive (by rw [id]; omega)
        (steps i (Nat.le_refl _) init positive small)
      rw [Nat.mul_succ,id] at next
      refine ⟨i+1,by omega,by omega,by omega,?_⟩
      intro t ht ht'
      rw [show t = i by omega]
      exact ⟨positive,small⟩
    obtain ⟨t,start,finish,pos,safe,prev⟩ := advance hb large hq hqb early positive small ready steps
    exact (ih (q*b^h-t) (by omega) finish pos safe (steps.later (by omega)) rfl).prepend
      prev (by omega)

end Classification.General.PreInner.Stride

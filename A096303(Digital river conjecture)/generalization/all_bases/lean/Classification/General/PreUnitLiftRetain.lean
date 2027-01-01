import Classification.General.PreUnitLiftLaw

/-!
Fixed-base retention through bQ, Q=b^n. Complement below b²Q with
the same clock and position width. A crossing from above the width
costs only O_b(n), while the starting floor is at least bQ. The
coefficient can be any integer above a fixed lower bound.
-/
namespace Classification.General.PreUnitLift
open PreUnitRecord

variable {b h n lo hi K H Z : Nat} {a A : Int} {f : Nat → Int}

def debt (b h : Nat) (f : Nat → Int) (s : Nat) :=
  (↑(b^h : Nat)-1-f (b^h-s)).toNat

theorem segment (hb : 2 ≤ b) (low : a ≤ A) (fee : (b-1)*h+a.natAbs ≤ H)
    (stop : hi ≤ b^h) (steps : Run b A lo hi f)
    (live : ∀ t, lo ≤ t → t < hi → 0 ≤ f t) :
    Reverse.Segment b (-a) H (b^h-hi) (b^h-lo) (debt b h f) := by
  intro s l u
  let t := b^h-1-s
  have left : lo ≤ t := by unfold t; omega
  have right : t < hi := by unfold t; omega
  have time := digits_complement hb h t (by omega)
  rw [show b^h-1-t=s by unfold t; omega] at time
  have pos := live t left right
  have step := steps t left right pos
  unfold Chart.positive at step
  have now : debt b h f s = (↑(b^h : Nat)-1-f (t+1)).toNat := by
    unfold debt
    rw [show b^h-s=t+1 by unfold t; omega]
  by_cases small : debt b h f s ≤ H
  · exact .inl small
  have charge : -a ≤ ↑a.natAbs := by simpa using Int.le_natAbs (a:=-a)
  have inside : (f t).toNat < b^h := by omega
  have state := digits_complement hb h _ inside
  have prev : debt b h f (s+1) = b^h-1-(f t).toNat := by
    unfold debt
    rw [show b^h-(s+1)=t by unfold t; omega]
    omega
  exact .inr ⟨b^h-1-(f t).toNat,Nat.le_of_eq prev.symm,by omega⟩

def Retain (b : Nat) (a : Int) (K n : Nat) : Prop :=
  ∀ {A : Int} {lo hi Z : Nat} {f : Nat → Int},
    a ≤ A → Z ≤ b^(n+1) → b^n/K ≤ Z → lo ≤ hi → hi ≤ b^(n+1) →
    (Z:Int) ≤ f lo → Run b A lo hi f →
    ∀ t, lo ≤ t → t ≤ hi → 0 ≤ f t ∧ (Z:Int) ≤ f t+↑(b^n/K : Nat)

theorem amount (hb : 2 ≤ b) (hk : 0 < K) (small : H ≤ b^(n+2)) :
    H/(b^2*K) ≤ b^n/K := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) (by omega : 0 < b))
  rw [Nat.mul_assoc,Nat.mul_comm K]
  rw [Nat.pow_add] at small
  exact Nat.le_trans (Nat.div_mul_le_self _ _) small

theorem retention (hb : 2 ≤ b) (a : Int) (hk : 0 < K) :
    ∃ N, ∀ n ≥ N, Retain b a K n := by
  have pos := Nat.mul_pos (Nat.pow_pos (n:=2) (by omega : 0 < b)) hk
  obtain ⟨T,back⟩ := Reverse.relative_bound hb (-a) pos
  obtain ⟨J,linear⟩ := affine_pow hb (b-1) ((b-1)+a.natAbs)
  refine ⟨T+J,?_⟩
  intro n hn A lo hi Z f low top enough ord stop init steps
  let H := b^(n+2)-Z
  have wide : 2*b^(n+1) ≤ b^(n+2) := by
    rw [Nat.pow_succ' (n:=n+1)]
    exact Nat.mul_le_mul_right _ hb
  have high : b^(n+1) ≤ H := by unfold H; omega
  have fit : (b-1)*(n+2)+a.natAbs ≤ H := by
    rw [Nat.mul_succ (b-1) (n+1),Nat.add_assoc]
    exact Nat.le_trans (Nat.le_of_lt (linear (n+1) (by omega))) high
  have size : T ≤ H := by have := pow_grows hb (n+1); omega
  have frac := amount hb hk (by unfold H; omega : H ≤ b^(n+2))
  have entry : debt b (n+2) f (b^(n+2)-lo) ≤ H := by
    unfold debt H
    rw [Nat.sub_sub_self (by omega : lo ≤ b^(n+2))]
    omega
  intro t l u
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have proof := segment hb low fit (by omega : t ≤ b^(n+2))
      (show Run b A lo t f from fun i li ui => steps i li (by omega))
      (fun i li ui => (ih i ui li (by omega)).1)
    have bound := back H size (Nat.sub_le_sub_left l _) proof entry
    unfold debt at bound
    rw [Nat.sub_sub_self (by omega : t ≤ b^(n+2))] at bound
    unfold H at *
    omega

end Classification.General.PreUnitLift

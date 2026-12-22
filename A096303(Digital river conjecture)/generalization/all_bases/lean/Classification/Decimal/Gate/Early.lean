import Classification.Decimal.Gate.Win
namespace Classification.Decimal.Restart
open Ascend Speed Envelope

variable {m V S a e i j X : Nat} {f : Nat → Nat}

/-- The signed comparison is bounded below by the ordinary one
    in shifted coordinates, including at an arbitrary carry. -/
theorem takeStep {P lo : Nat} (h : lo+D.s i≤X+D.s X+a) :
    ∃ Y, Move P a e i X Y ∧ lo≤Y := by
  have := D.addSmall i (extra P e X)
  unfold Move
  exact ⟨X+D.s X+a+extra P e X-D.s (i+extra P e X),by omega,by omega⟩

theorem earlyStep (ha : 2≤a) (ctl : Control m V S f) (time : i+1+j=10^m)
    (le : 10^(m+2)≤X+1+f (j+1)) :
    ∃ Y, Move (10^(m+2)) a e i X Y ∧ 10^(m+2)≤Y+1+f j := by
  have big : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤m+2)
  have room := ctl.room
  have bound := ctl.cap.bound j (by omega)
  have comp : D.s (10^m-1-j)+D.s j=9*m :=
    D.complement m j (by change j<10^m;omega)
  rw [show 10^m-1-j=i by omega] at comp
  suffices h : 10^(m+2)+D.s i≤X+D.s X+a+1+f j by
    obtain ⟨Y,g,lo⟩ := takeStep (P:=10^(m+2)) (e:=e)
      (lo:=10^(m+2)-1-f j) (by omega : 10^(m+2)-1-f j+D.s i≤X+D.s X+a)
    exact ⟨Y,g,by omega⟩
  by_cases pos : 10^(m+2)≤X
  · have := ctl.cap.fall j (by omega)
    have := D.s_pos X (by omega)
    omega
  let r := 10^(m+2)-1-X
  have g := ctl.cap.stay j (by omega) r (by unfold r;omega)
  have w : D.s (10^(m+2)-1-r)+D.s r=9*(m+2) :=
    D.complement (m+2) r (by change r<10^(m+2);unfold r;omega)
  rw [show 10^(m+2)-1-r=X by unfold r;omega] at w
  unfold r at *;omega

def Starts (m a e : Nat) :=
  ∀ t x, t≤11 → (m=2 → t≤1) → Tagged (a+1) 0 (10^m+t) x →
    Win (10^(m+2)) a e (10^m+t) (10^(m+2)+x)

theorem atClock (ha : 2≤a) (hm : 2≤m) (ctl : Control m V S f)
    (later : Starts m a e) (le : 10^(m+2)≤X+1+V)
    (tag : Tagged a 0 (10^m) X) :
    Win (10^(m+2)) a e (10^m) X := by
  let gain := 9*m-S
  have nine := ctl.eleven
  have g : gain+S=9*m ∧ V<11*gain := by unfold gain;omega
  have big : 100≤10^m := D.pow_mono hm
  have pos : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤m+2)
  have room := ctl.room
  suffices run : ∀ n t z, n+t=11 → Tagged a 0 (10^m+t) z →
      (m=2 → t≤1 ∧ (t=1 → 10^(m+2)≤z)) →
      10^(m+2)≤z+1+V → 10^(m+2)≤z+n*gain →
      Win (10^(m+2)) a e (10^m+t) z from
    run 11 0 X rfl tag (by omega) le (by omega)
  intro n
  induction n with
  | zero =>
    intro t z time phase tiny _ high
    rw [Nat.zero_mul,Nat.add_zero z] at high
    rw [← Nat.add_sub_of_le high] at phase ⊢
    exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
  | succ n ih =>
    intro t z time phase tiny small high
    by_cases done : 10^(m+2)≤z
    · rw [← Nat.add_sub_of_le done] at phase ⊢
      exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
    let r := 10^(m+2)-1-z
    have hr : r≤V := by unfold r;omega
    have := ctl.digits r hr
    have d : D.s (10^(m+2)-1-r)+D.s r=9*(m+2) :=
      D.complement _ _ (by change r<10^(m+2);omega)
    rw [show 10^(m+2)-1-r=z by unfold r;omega] at d
    have clk := prefixDigits (Nat.dvd_refl (10^m)) (by omega : t<10^m)
    rw [show D.s (10^m)=1 from D.powSum m] at clk
    have : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    obtain ⟨Y,step,lo⟩ := takeStep (P:=10^(m+2)) (e:=e)
      (show z+gain+D.s (10^m+t)≤z+D.s z+a by omega)
    rw [Nat.succ_mul n] at high
    apply Win.step step
    apply ih (t+1) Y (by omega) (taggedStep step phase) _ (by omega) (by omega)
    intro eq
    have := ctl.two eq
    have := tiny eq
    have cost : D.s t=0 := by rw [show t=0 by omega,D.s_zero]
    have := D.addSmall (10^m+t) (extra (10^(m+2)) e z)
    unfold Move at step
    unfold r at hr;omega

theorem approach (ha : 2≤a) (hm : 2≤m) (later : Starts m a e)
    (time : i≤10^m) (pos : 10^(m+2)≤X) (tag : Tagged a 0 i X) :
    Win (10^(m+2)) a e i X := by
  obtain ⟨V,S,f,ctl⟩ := control m hm
  suffices run : ∀ j t z, t+j=10^m → Tagged a 0 t z → 10^(m+2)≤z+1+f j →
      Win (10^(m+2)) a e t z from run (10^m-i) i X (by omega) tag (by omega)
  intro j
  induction j with
  | zero =>
    intro t z time g le
    rw [Nat.add_zero] at time;subst t
    have := ctl.cap.bound 0 (Nat.zero_le _)
    exact atClock ha hm ctl later (by omega) g
  | succ j ih =>
    intro t z time g le
    obtain ⟨Y,step,lo⟩ := earlyStep (e:=e) ha ctl (by omega : t+1+j=10^m) le
    exact .step step (ih (t+1) Y (by omega) (taggedStep step g) lo)

end Classification.Decimal.Restart

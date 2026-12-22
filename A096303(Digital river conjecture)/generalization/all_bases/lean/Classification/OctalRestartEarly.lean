import Classification.OctalWin
namespace Classification.Octal.Restart
open Ascend Speed Envelope

variable {m V S a e i j X : Nat} {f : Nat → Nat}

/-- The signed comparison is bounded below by the ordinary one
    in shifted coordinates, including at an arbitrary carry. -/
theorem takeStep {P lo : Nat} (h : lo+O.s i≤X+O.s X+a) :
    ∃ Y, Move P a e i X Y ∧ lo≤Y := by
  have := O.addSmall i (extra P e X)
  unfold Move
  exact ⟨X+O.s X+a+extra P e X-O.s (i+extra P e X),by omega,by omega⟩

theorem earlyStep (ha : 1≤a) (ctl : Control m V S f) (time : i+1+j=8^m)
    (le : 8^(m+2)≤X+1+f (j+1)) :
    ∃ Y, Move (8^(m+2)) a e i X Y ∧ 8^(m+2)≤Y+1+f j := by
  have big : 8^m≤8^(m+2) := O.pow_mono (by omega : m≤m+2)
  have room := ctl.room
  have bound := ctl.cap.bound j (by omega)
  have comp : O.s (8^m-1-j)+O.s j=7*m :=
    O.complement m j (by change j<8^m;omega)
  rw [show 8^m-1-j=i by omega] at comp
  suffices h : 8^(m+2)+O.s i≤X+O.s X+a+1+f j by
    obtain ⟨Y,g,lo⟩ := takeStep (P:=8^(m+2)) (e:=e)
      (lo:=8^(m+2)-1-f j) (by omega : 8^(m+2)-1-f j+O.s i≤X+O.s X+a)
    exact ⟨Y,g,by omega⟩
  by_cases pos : 8^(m+2)≤X
  · have := ctl.cap.fall j (by omega)
    have := O.s_pos X (by omega)
    omega
  let r := 8^(m+2)-1-X
  have g := ctl.cap.stay j (by omega) r (by unfold r;omega)
  have w : O.s (8^(m+2)-1-r)+O.s r=7*(m+2) :=
    O.complement (m+2) r (by change r<8^(m+2);unfold r;omega)
  rw [show 8^(m+2)-1-r=X by unfold r;omega] at w
  unfold r at *;omega

def Starts (m a e : Nat) :=
  ∀ t x, t≤9 → (m=2 → t≤1) → Tagged a (a+1) 0 (8^m+t) x →
    Win (8^(m+2)) a e (8^m+t) (8^(m+2)+x)

theorem atClock (ha : 1≤a) (hm : 2≤m) (ctl : Control m V S f)
    (later : Starts m a e) (le : 8^(m+2)≤X+1+V)
    (tag : Tagged a a 0 (8^m) X) :
    Win (8^(m+2)) a e (8^m) X := by
  let gain := 7*m-S
  have nine := ctl.nine
  have g : gain+S=7*m ∧ V<9*gain := by unfold gain;omega
  have big : 64≤8^m := O.pow_mono hm
  have pos : 8^m≤8^(m+2) := O.pow_mono (by omega : m≤m+2)
  have room := ctl.room
  suffices run : ∀ n t z, n+t=9 → Tagged a a 0 (8^m+t) z →
      (m=2 → t≤1 ∧ (t=1 → 8^(m+2)≤z)) →
      8^(m+2)≤z+1+V → 8^(m+2)≤z+n*gain →
      Win (8^(m+2)) a e (8^m+t) z from
    run 9 0 X rfl tag (by omega) le (by omega)
  intro n
  induction n with
  | zero =>
    intro t z time phase tiny _ high
    rw [Nat.zero_mul,Nat.add_zero z] at high
    rw [← Nat.add_sub_of_le high] at phase ⊢
    exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
  | succ n ih =>
    intro t z time phase tiny small high
    by_cases done : 8^(m+2)≤z
    · rw [← Nat.add_sub_of_le done] at phase ⊢
      exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
    let r := 8^(m+2)-1-z
    have hr : r≤V := by unfold r;omega
    have := ctl.digits r hr
    have d : O.s (8^(m+2)-1-r)+O.s r=7*(m+2) :=
      O.complement _ _ (by change r<8^(m+2);omega)
    rw [show 8^(m+2)-1-r=z by unfold r;omega] at d
    have clk := prefixDigits (Nat.dvd_refl (8^m)) (by omega : t<8^m)
    rw [show O.s (8^m)=1 from O.powSum m] at clk
    have : O.s t≤7 := O.lowInclusive (u:=1) (by decide) (by change t≤8;omega)
    obtain ⟨Y,step,lo⟩ := takeStep (P:=8^(m+2)) (e:=e)
      (show z+gain+O.s (8^m+t)≤z+O.s z+a by omega)
    rw [Nat.succ_mul n] at high
    apply Win.step step
    apply ih (t+1) Y (by omega) (taggedStep step phase) _ (by omega) (by omega)
    intro eq
    have := ctl.two eq
    have := tiny eq
    have cost : O.s t=0 := by rw [show t=0 by omega,O.s_zero]
    have := O.addSmall (8^m+t) (extra (8^(m+2)) e z)
    unfold Move at step
    unfold r at hr;omega

theorem approach (ha : 1≤a) (hm : 2≤m) (later : Starts m a e)
    (time : i≤8^m) (pos : 8^(m+2)≤X) (tag : Tagged a a 0 i X) :
    Win (8^(m+2)) a e i X := by
  obtain ⟨V,S,f,ctl⟩ := control m hm
  suffices run : ∀ j t z, t+j=8^m → Tagged a a 0 t z → 8^(m+2)≤z+1+f j →
      Win (8^(m+2)) a e t z from run (8^m-i) i X (by omega) tag (by omega)
  intro j
  induction j with
  | zero =>
    intro t z time g le
    rw [Nat.add_zero] at time;subst t
    have := ctl.cap.bound 0 (Nat.zero_le _)
    exact atClock ha hm ctl later (by omega) g
  | succ j ih =>
    intro t z time g le
    obtain ⟨Y,step,lo⟩ := earlyStep (e:=e) ha ctl (by omega : t+1+j=8^m) le
    exact .step step (ih (t+1) Y (by omega) (taggedStep step g) lo)

end Classification.Octal.Restart

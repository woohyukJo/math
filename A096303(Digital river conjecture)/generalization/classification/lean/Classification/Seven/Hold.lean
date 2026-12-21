import Classification.Seven.Highest
import Classification.Seven.Reverse

namespace Classification.Seven

/-- In the two final 343-blocks the complementary suffix has
    digit sum at most 19. -/
private theorem nearTop {h I x : Nat} (eq : I+686=7^h)
    (top : I≤x) (lim : x<I+686) : R.s (I-1)≤R.s x+17 := by
  let r := 7^h-1-x
  have small : r<686 := by unfold r;omega
  have split : R.s r=R.s (r/343)+R.s (r%343) := R.splitDigit r 3
  rw [R.small (r/343) (by change _<7;omega)] at split
  have : R.s (r%343)≤18 := R.lowDigits 3 _ (by change _<343;omega)
  have whole : R.s (7^h-1-r)+R.s r=6*h :=
    R.complement h _ (by change _<7^h;omega)
  rw [show 7^h-1-r=x by unfold r;omega] at whole
  by_cases zero : I=0
  · rw [zero,Nat.zero_sub,R.s_zero];omega
  have prev : R.s (7^h-1-686)+R.s 686=6*h :=
    R.complement h _ (by change _<7^h;omega)
  rw [show 7^h-1-686=I-1 by omega,digEq 686 (by decide),show dig 686=2 by decide] at prev
  omega

private theorem holdCeiling :
    ∃ f : Nat → Nat, ∀ j, f j≤27 ∧ 15≤f j+R.s j ∧
      ∀ r≤f (j+1), r+R.s r≤f j+1+R.s j := by
  obtain ⟨f,g⟩ := ReverseWord.periodic (by decide : 3≤5) (by decide : 27<2401)
    (by decide +kernel : ReverseWord.check 0 16 0 1 27 (7^3) 27=true)
  exact ⟨f,fun j => ⟨(g j).2.1,by have := (g j).2.2.1;omega,(g j).2.2.2⟩⟩

theorem hold {h I i x : Nat} (hh : 7≤h) (eq : I+686=7^h) (early : i≤I)
    (near : I≤i+343) (top : I≤x)
    (cap : ∀ j z, Path 1 i x j z → j≤I → z<I+686) :
    ∃ y, I≤y+28 ∧ Path 1 i x I y := by
  obtain ⟨f,g⟩ := holdCeiling
  have big : 2401≤7^h := R.pow_mono (by omega : 4≤h)
  have div : 7^3 ∣ I := by
    have d : 343 ∣ 7^h := Nat.pow_dvd_pow 7 (by omega : 3≤h)
    change 343 ∣ I
    omega
  suffices go : ∀ n t v, t+n=I → n≤343 → Path 1 i x t v → I≤v+1+f n →
      ∃ y, I≤y+28 ∧ Path 1 t v I y from
    go (I-i) i x (by omega) (by omega) (.refl _ _) (by omega)
  intro n
  induction n with
  | zero =>
    intro t v stop _ _ bound
    have := (g 0).1
    rw [show I=t by omega]
    exact ⟨v,by omega,.refl _ _⟩
  | succ n ih =>
    intro t v stop size path bound
    have clock := leftDigits div (by omega) (by omega : n<7^3)
    rw [show I-1-n=t by omega] at clock
    have limit := (g n).1
    have enough : I+R.s t≤v+R.s v+1+1+f n := by
      by_cases high : I≤v
      · have := nearTop eq high (cap t v path (by omega))
        have := (g n).2.1
        omega
      have := (g (n+1)).1
      have d := leftDigits div (by omega) (by omega : I-1-v<7^3)
      rw [show I-1-(I-1-v)=v by omega] at d
      have := (g n).2.2 (I-1-v) (by omega)
      omega
    let w := v+R.s v+1-R.s t
    have rule : w+R.s t=v+R.s v+1 := by unfold w;omega
    obtain ⟨y,low,p⟩ := ih (t+1) w (by omega) (by omega)
      (path.trans (.step rule (.refl _ _))) (by omega)
    exact ⟨y,low,.step rule p⟩

end Classification.Seven

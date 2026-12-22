import Classification.OctalHighGap
namespace Classification.Octal.Timing
open Ascend Speed Clock GateBound
variable {m p q i x : Nat}

theorem hold (hm : 64≤m)
    (pair : p=16 ∧ q=6 ∨ p=1 ∧ q=7)
    (time : i≤p*8^m) (since : p*8^m≤i+8*8^m) (top : q*8^m≤x) :
    ∃ y, (q-1)*8^m≤y ∧ Path 5 i x (p*8^m) y := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨g,b⟩ := ctl.wide (by omega)
  have size := ctl.room
  have pos : 0<8^m := O.pow_pos _
  have I : 0<p*8^m := Nat.mul_pos (by omega) pos
  have J : 8^m≤q*8^m := Nat.le_mul_of_pos_left _ (by omega)
  have weights : O.s (p-1)≤8 ∧ 5≤O.s (q-1) ∧ 6≤O.s q := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide),digEq _ (by decide)] <;> decide
  have grow : 16*m+16<8^m := O.linearGrowth m (by omega)
  suffices go : ∀ n t z, t+n=p*8^m → n≤8^(m+1) → q*8^m≤z+1+g n →
      ∃ y, (q-1)*8^m≤y ∧ Path 5 t z (p*8^m) y from
    go (p*8^m-i) i x (by omega) (by rw [Nat.pow_succ'];omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,by rw [Nat.sub_mul,Nat.one_mul];omega,.refl _ _⟩
  | succ n ih =>
    intro t z e small low
    have cap := b.bound n (by omega)
    have cost : O.s t+O.s n=O.s (p-1)+7*m := by
      rw [← High.boundaryDigits p m (by omega),← show p*8^m-1-n=t by omega]
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact leftDigits (m:=m+1) (by rw [Nat.pow_succ'];exact ⟨2,by omega⟩) I small
      · exact leftDigits (Nat.dvd_mul_left (8^m) 1) I (by omega)
    have goal : q*8^m+O.s t≤z+O.s z+5+1+g n := by
      by_cases reached : q*8^m≤z
      · have := b.fall n small
        by_cases far : q*8^m+8^m≤z
        · omega
        have d : O.s (q*8^m+(z-q*8^m))=O.s q+O.s (z-q*8^m) :=
          O.prefixSum _ m _ (by change _<8^m;omega)
        rw [Nat.add_sub_of_le reached] at d
        omega
      let r := q*8^m-1-z
      have := b.bound (n+1) small
      have d := leftDigits (Nat.dvd_mul_left (8^m) q) (by omega)
        (show r<8^m by unfold r;omega)
      rw [show q*8^m-1-r=z by unfold r;omega,High.boundaryDigits q m (by omega)] at d
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+O.s z+5-O.s t
    have step : y+O.s t=z+O.s z+5 := by unfold y;omega
    obtain ⟨v,h,r⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step r⟩

variable {h u c j y r n : Nat} {w : Int}

theorem follow (s : Setup O h c u) (p : Run O h c u i r x)
    (path : Path c i x j y) (time : j≤8^h)
    (quiet : ∀ k, i≤k → k<j → ¬RepeatAt h c u k) :
    Run O h c u j r y := by
  induction path with
  | refl => exact p
  | @step k z v t a eq tail ih =>
    have := tail.order
    have ok := (safe O s.large (fits O s) s.init p (by change k<8^h;omega)).1
    have lt : trial O h c k z<((8^h:Nat):Int) := by
      by_cases good : trial O h c k z<((8^h:Nat):Int)
      · exact good
      exact False.elim (quiet k (by omega) (by omega) ⟨r,z,p,by omega⟩)
    have next := Run.advance p ok lt
    rw [show trial O h c k z=(v:Int) by rw [trial,if_pos (by omega),Int.toNat_ofNat];omega] at next
    exact ih next time (fun l lo => quiet l (by omega))

theorem observed (s : Setup O h c u) (hi : j<8^h) (p : Run O h c u j n w)
    (large : ((7*h+c:Nat):Int)≤w) (other : Run O h c u j r y)
    (ready : trial O h c j w<((8^h:Nat):Int)) : w=y := by
  have lt : trial O h c j y<((8^h:Nat):Int) := by
    by_cases good : trial O h c j y<((8^h:Nat):Int)
    · exact good
    have := (RunOrder.afterRepeat s hi ⟨r,y,other,by omega⟩ p ready).2
    omega
  exact (RunOrder.readyUnique s hi p ready other lt).2

end Classification.Octal.Timing

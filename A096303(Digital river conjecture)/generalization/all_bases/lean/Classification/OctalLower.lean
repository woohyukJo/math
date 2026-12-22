import Classification.OctalLong
namespace Classification.Octal.Ascend

variable {C c p m V i x E a : Nat}

theorem shortSum (le : x<2*8^p) : O.s x≤7*p+1 := by
  have t : x/8^p<2 := (Nat.div_lt_iff_lt_mul (by exact O.pow_pos p : 0<8^p)).mpr le
  have g : O.s x=O.s (x/8^p)+O.s (x%8^p) := O.splitDigit x p
  have u : O.s (x%8^p)≤7*p := O.lowDigits _ _ (Nat.mod_lt _ (O.pow_pos p))
  rw [O.small (x/8^p) (by change x/8^p<8;omega)] at g
  omega

theorem nineSteps (hc : 1≤c) (order : 74≤m)
    (align : 8^m ∣ C) (pos : 0<C) (drop : O.s (C-1)+1=O.s C+7*m)
    (lim : V<8^m) (length : V<2*8^p) (budget : V+9*(7*p+8)<9*(7*m))
    (le : x≤V) : Return C c 9 C (C-1-x) := by
  have sz := Nat.le_of_dvd pos align
  have bd := boundary (Nat.dvd_trans (Nat.pow_dvd_pow 8 (by omega : 2≤m)) align) pos drop
  let gain := 7*m-(7*p+8)
  have delta : gain+(7*p+8)=7*m ∧ V<9*gain := by unfold gain;omega
  suffices g : ∀ n t r : Nat, t+n=9 → r≤V → r<n*gain →
      Return C c 9 (C+t) (C-1-r) from g 9 0 x rfl le (by omega)
  intro n
  induction n with
  | zero => intro t r _ _ lt;rw [Nat.zero_mul] at lt;omega
  | succ n ih =>
    intro t r eq small left
    rw [Nat.succ_mul] at left
    have h := shortSum (p:=p) (x:=r) (by omega)
    have d := leftDigits align pos (by omega : r<8^m)
    have b := bd.above t (by omega)
    have low : O.s t≤7 := O.lowInclusive (u:=1) (by decide) (by change t≤8;omega)
    let y := C-1-r+O.s (C-1-r)+c-O.s (C+t)
    have step : y+O.s (C+t)=C-1-r+O.s (C-1-r)+c := by unfold y;omega
    by_cases top : C≤y
    · exact ⟨C+t+1,y,by omega,by omega,top,.step step (.refl _ _)⟩
    have dec : C-1-y+gain≤r := by omega
    obtain ⟨j,z,prog,time,up,path⟩ := ih (t+1) (C-1-y) (by omega) (by omega) (by omega)
    rw [show C-1-(C-1-y)=y by omega] at path
    exact ⟨j,z,by omega,time,up,.step step path⟩

theorem largeFall (hc : 1≤c) : LargeFall c := by
  intro m C i x j order align drop time small high digitBound
  by_cases short : m≤73
  · exact mediumFall hc order short align drop time small high digitBound
  obtain ⟨p,V,rev,lim,budget⟩ := longCeiling (7*m) (by omega)
  have big : 300*m+600<8^m := Reverse.growth O m (by omega)
  have room : V<8^m := by omega
  exact fallFromRev hc align drop time small high digitBound room rev
    (fun _ le => nineSteps hc (by omega) align (by omega) drop room lim budget le)

/-- Unconditional aligned lower bound for both terminal words and
    their preceding coefficients. -/
theorem alignedLower (base : Case a c) (align : 64 ∣ E) (positive : 0<E)
    (hi : i≤2) (ph : allowed a c i x=true)
    (start : i=2 → c=a+1 ∨ 10≤x) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y :=
  lower base (largeFall (by have := base.base;have := base.coeff;omega))
    align positive hi ph start

theorem fromReady (base : Case a c) (align : 64 ∣ E) (time : i≤E)
    (r : Ready C i x) (ph : allowed a c i x=true) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y :=
  attain base (largeFall (by have := base.base;have := base.coeff;omega)) align time r ph

end Classification.Octal.Ascend

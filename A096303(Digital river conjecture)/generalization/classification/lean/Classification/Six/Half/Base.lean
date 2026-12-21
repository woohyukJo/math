import Classification.Six.One.Route
import Classification.Six.Fast.Speed

namespace Classification.Six.Half

variable {i x c : Nat}

/-- Up to clock 12 the digit cost is at most six. Starting at a
    multiple of 36, the leading digit pays the part not covered by c. -/
private theorem toTwelve {a i x : Nat} (time : i≤12) (small : a≤5)
    (pay : 6≤a+c) (low : a*36≤x) : ∃ v, a*36≤v ∧ Path c i x 12 v := by
  by_cases last : i=12
  · subst i;exact ⟨x,low,.refl _ _⟩
  have cost : R.s i≤6 := by
    have e : R.s i=R.s (i/6)+i%6 := R.s_div _
    rw [R.small (i/6) (by change _<6;omega)] at e
    omega
  let v := x+R.s x+c-R.s i
  have enough : a*36+R.s i≤x+R.s x+c := by
    by_cases high : 216≤x
    · omega
    have e : R.s x=R.s (x/36)+R.s (x%36) := R.splitDigit x 2
    rw [R.small (x/36) (by change _<6;omega)] at e
    omega
  have endp : a*36≤v := by unfold v;omega
  obtain ⟨w,h,p⟩ := toTwelve (by omega : i+1≤12) small pay endp
  exact ⟨w,h,.step (by unfold v;omega) p⟩
termination_by 12-i
decreasing_by omega

private def round (c i v : Nat) := v+(i+1+4*(v+c+One.code (36-i%36)))%5

private def score (v : Nat) :=
  min (v+dig v) (min (v+5+dig (v+5)) (min (v+10+dig (v+10)) (v+15+dig (v+15))))

/-- Each later candidate is at least 20 above the first. No input
    below 1296 has digit sum above 20. -/
private theorem scoreBound {v : Nat} (hi : v<1296) (le : v≤x) (eq : v%5=x%5) :
    score v≤x+R.s x := by
  unfold score
  by_cases far : v+20≤x
  · have : R.s v≤20 := R.lowDigits 4 _ hi
    rw [← digEq v (by omega)];omega
  rw [digEq x (by omega)]
  rcases (show x=v ∨ x=v+5 ∨ x=v+10 ∨ x=v+15 by omega) with rfl|rfl|rfl|rfl <;> omega

private def scan (c H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (H≤v)
  | n+1,i,v =>
    let next := score (round c i v)+c
    decide (H≤v) || (decide (dig i≤next) && scan c H n (i+1) (next-dig i))

set_option maxHeartbeats 2000000 in
private theorem checks : scan 3 324 117 12 0=true ∧ scan 3 540 93 12 108=true ∧
    scan 2 432 82 12 144=true ∧ scan 6 432 62 12 0=true := by decide +kernel

private theorem sound {n v H : Nat} (time : i+n≤216) (small : H≤1296)
    (le : v≤x) (tag : One.Mark c i x) (g : scan c H n i v=true) :
    ∃ j y, j≤i+n ∧ H≤y ∧ Path c i x j y := by
  induction n generalizing i x v with
  | zero =>
    rw [scan,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : H≤x
    · exact ⟨i,x,by omega,high,.refl _ _⟩
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left (by omega)
    have cand : round c i v≤x ∧ round c i v%5=x%5 := by
      unfold round;rw [← tag];unfold phase;omega
    have b := scoreBound (by omega : round c i v<1296) cand.1 cand.2
    have := digEq i (by omega)
    let y := x+R.s x+c-R.s i
    have eq : y+R.s i=x+R.s x+c := by unfold y;omega
    obtain ⟨j,z,lim,hit,path⟩ := ih (by omega) (by unfold y;omega) (tag.next eq) next
    exact ⟨j,z,by omega,hit,.step eq path⟩

theorem baseA {x : Nat} (tag : One.Mark 3 12 x) :
    ∃ j y, j≤216 ∧ 324≤y ∧ Path 3 12 x j y := by
  obtain ⟨j,y,lim,top,p⟩ := sound (by decide) (by decide) (Nat.zero_le x) tag checks.1
  exact ⟨j,y,by omega,top,p⟩

theorem baseB {i x : Nat} (time : i≤12) (low : 108≤x) (tag : One.Mark 3 i x) :
    ∃ j y, j≤216 ∧ 540≤y ∧ Path 3 i x j y := by
  obtain ⟨v,h,r⟩ := toTwelve (a:=3) (c:=3) time (by decide) (by decide) low
  obtain ⟨j,y,lim,top,p⟩ := sound (by decide) (by decide) h ((One.ofPath r).mark tag) checks.2.1
  exact ⟨j,y,by omega,top,r.trans p⟩

theorem baseC {i x : Nat} (time : i≤12) (low : 144≤x) (tag : One.Mark 2 i x) :
    ∃ j y, j≤216 ∧ 432≤y ∧ Path 2 i x j y := by
  obtain ⟨v,h,r⟩ := toTwelve (a:=4) (c:=2) time (by decide) (by decide) low
  obtain ⟨j,y,lim,top,p⟩ := sound (by decide) (by decide) h ((One.ofPath r).mark tag) checks.2.2.1
  exact ⟨j,y,by omega,top,r.trans p⟩

theorem boost {i x T : Nat} (time : i≤12) (tag : One.Mark 6 i x)
    (div : 36 ∣ T) (size : 72≤T) :
    ∃ j y, j≤T+2 ∧ 6*T≤y ∧ Path 6 i x j y := by
  obtain ⟨v,h,r⟩ := toTwelve (a:=0) (c:=6) time (by decide) (by decide) (Nat.zero_le x)
  have mark := (One.ofPath r).mark tag
  have ph : Tagged 1 6 0 12 v := by rw [Tagged,mark];decide
  obtain ⟨j,y,lim,top,p⟩ := sound (by decide) (by decide) h mark checks.2.2.2
  obtain ⟨k,z,clock,hit,q⟩ := Fast.reachSix (by decide) div (by decide) size lim top (p.tag ph)
  exact ⟨k,z,clock,hit,r.trans (p.trans q)⟩

end Classification.Six.Half

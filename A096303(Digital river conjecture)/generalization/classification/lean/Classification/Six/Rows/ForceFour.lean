import Classification.Six.Rows.Retain

namespace Classification.Six.Rows
open Half (Hit clean balanced div36 pathMark)

variable {n i x : Nat} {f : Nat → Nat}

/-- Translate the clock alone, with no restriction on the initial
    position or on the height of the final step. -/
private theorem moveClock {d a l w : Nat} (hn : 2≤n)
    (price : balanced 3 a d 0=true) (clk : clean d l=true)
    (tag : One.Mark 3 (d*6^n+i) x)
    (go : One.Mark a i x → Hit a i x (l*6^n) (w*6^n)) :
    Hit 3 (d*6^n+i) x ((d+l)*6^n) (w*6^n) := by
  have eq : 3+R.s 0=a+R.s (d*6^n) := by
    have h := Half.scaleEq n price
    rw [Nat.zero_mul] at h
    exact h
  have localTag : One.Mark a i x :=
    Half.mark (Nat.dvd_trans (by decide : 4 ∣ 36) (div36 _ hn)) eq
      (by rw [Nat.zero_add];exact tag)
  obtain ⟨j,y,time,top,p⟩ := go localTag
  have h := Half.lift (fun _ h => Half.splitPrefix n clk h)
    (by intro v _;rw [Nat.zero_add,R.s_zero,Nat.zero_add]) eq time top p
  rw [Nat.zero_add,Nat.zero_add] at h
  rw [Nat.add_mul]
  exact h

/-- Both intermediate levels may be reached before their prescribed
    clocks. Keep the level within the reverse ceiling, then regain it. -/
private theorem restore {d q : Nat} (s : Sort.Scale (n+2) f)
    (choice : (d=6 ∧ q=4) ∨ (d=12 ∧ q=12))
    (h : Hit 3 i x (d*6^n) (q*6^n)) :
    ∃ t v, t≤2 ∧ q*6^n≤v ∧ Path 3 i x (d*6^n+t) v := by
  have hh := s.big
  have hn : 2≤n := by omega
  have big : 300*n+600<6^n := Reverse.growth R n (by omega)
  have clock : ∀ u<d*6^n, R.s (d*6^n-1-u)+R.s u=R.s (d*6^n-1) := by
    rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (Half.row hn (by decide : Half.test 0 3 6 9=true)).cost
    exact (Half.row hn (by decide : Half.test 0 3 12 21=true)).cost
  have size : 20*(n+2)≤q*6^n := by
    have := Nat.le_mul_of_pos_left (6^n) (by omega : 0<q)
    omega
  have numbers : R.s (d*6^n-1)≤5*(n+2)+10 ∧
      R.s (d*6^n-1)≤R.s (q*6^n-1)+3+6 ∧
      5*(n+2)≤R.s (q*6^n-1)+3+15 ∧ R.s (d*6^n)≤10 := by
    rw [Half.prior (by omega : 0<d),Half.prior (by omega : 0<q),Half.scaled]
    rw [digEq (d-1) (by omega),digEq (q-1) (by omega),digEq d (by omega)]
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold dig <;> omega
  obtain ⟨j,y,time,top,p⟩ := h
  obtain ⟨z,low,r⟩ := retain (c:=3) s time top size clock numbers.1 numbers.2.1
  obtain ⟨t,v,lim,high,_,b⟩ := regain (I:=d*6^n) (c:=3) s size low numbers.2.2.1 numbers.2.2.2
  exact ⟨t,v,lim,high,p.trans (r.trans b)⟩

private theorem finalWord (s : Sort.Scale (n+2) f) (time : i≤2)
    (top : 12*6^n≤x) (tag : One.Mark 3 (12*6^n+i) x) :
    Hit 3 (12*6^n+i) x (36*6^n) (36*6^n) := by
  have hh := s.big
  have hn : 2≤n := by omega
  have big : 36≤6^n := R.pow_mono hn
  let B := 12*6^n
  have gain : R.s B+17≤R.s (B-1)+3 := by
    unfold B
    rw [Half.scaled,Half.prior (by decide : 0<12),digEq 12 (by decide),
      digEq (12-1) (by decide)]
    unfold dig;omega
  have light : R.s B≤3+4 := by unfold B;rw [Half.scaled,digEq 12 (by decide)];decide
  have offset : B+(x-B)=x := Nat.add_sub_of_le top
  obtain ⟨w,p⟩ := Half.twelve (I:=B) (X:=B) (j:=i) (v:=x-B) (c:=3)
    (div36 _ hn) (div36 _ hn) (by unfold B;omega) rfl gain light (by omega)
    (by rw [offset];exact tag)
  rw [offset] at p
  apply Hit.pre _ p
  have move := Half.transfer (i:=12) (x:=w) hn (by decide : balanced 3 3 12 12=true)
    (by decide : clean 12 24=true) (by decide : clean 12 24=true)
    (Nat.le_refl _) (Nat.le_refl _) (pathMark p tag)
  rw [show 36*6^n=12*6^n+24*6^n by omega]
  apply move
  intro localTag
  obtain ⟨a,b⟩ := Half.pair hn
  exact (Half.early hn a b localTag).loosen (by omega) (by omega)

theorem forceFour {h i x : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (time : i≤6) (low : i≤x) (tag : One.Mark 3 (2*6^(h-2)+i) x) :
    Hit 3 (2*6^(h-2)+i) x (6^h) (6^h) := by
  have hh := s.big
  obtain ⟨n,rfl⟩ : ∃ n, h=n+2 := ⟨h-2,by omega⟩
  rw [Nat.add_sub_cancel] at tag ⊢
  rw [Nat.pow_add,Nat.mul_comm (6^n) (6^2)]
  have hn : 2≤n := by omega
  have big : 36≤6^n := R.pow_mono hn
  have first : Hit 3 (2*6^n+i) x (6*6^n) (4*6^n) := by
    apply moveClock (l:=4) hn (by decide : balanced 3 1 2 0=true) (by decide) tag
    intro localTag
    exact Six.exit (by unfold Mode;decide) (Half.tagged localTag) (div36 4 hn)
      (by omega) (by omega)
  obtain ⟨t,v,lim,high,p⟩ := restore s (by decide : (6=6 ∧ 4=4) ∨ (6=12 ∧ 4=12)) first
  have second : Hit 3 (6*6^n+t) v (12*6^n) (12*6^n) := by
    apply moveClock (l:=6) hn (by decide : balanced 3 2 6 0=true) (by decide) (pathMark p tag)
    exact Half.twoThirds hn (by omega) high
  obtain ⟨j,y,bound,top,r⟩ := restore s (by decide : (12=6 ∧ 12=4) ∨ (12=12 ∧ 12=12)) second
  exact (finalWord s bound top (pathMark (p.trans r) tag)).pre (p.trans r)

end Classification.Six.Rows

import Classification.Seven.Peak
import Classification.Seven.Scan

namespace Classification.Seven

def Large := ∀ r, 7≤r → Bound 1 0 (7^r) (7^(r-3)-1) (2*7^r-687) (7^r+6*r)

variable {h i x j y C m n H V W L : Nat}

/-- Complementation bounds the injection from every point below C. -/
private theorem origin (before : C<7^h) (near : 7^h≤C+7^m)
    (align : 7^n ∣ C) (pos : 1≤n) (room : 6*m≤H)
    (rule : Bound 1 0 (7^n) H V W) : Block 1 0 C (7^n) C H V W := by
  obtain ⟨q,eq⟩ := align
  rw [Nat.mul_comm] at eq
  have digit : R.s C=R.s q := by
    have g : R.s (q*7^n+0)=R.s q+R.s 0 := R.prefixSum q _ _ (R.pow_pos _)
    simpa only [Nat.add_zero,R.s_zero,← eq] using g
  have b : Block 1 0 (q*7^n) (7^n) C H V W := by
    apply translate pos _ _ rule
    · omega
    intro z hz
    have : R.s z≤6*h := R.lowDigits h _ (by change _<7^h;omega)
    have a : R.s (7^h-1-C)+R.s C=6*h := R.complement h C before
    have : R.s (7^h-1-C)≤6*m := R.lowDigits m _ (by change _<7^m;omega)
    omega
  rwa [← eq] at b

private theorem enter (p : Track 1 0 i x j y) (tag : Tagged 1 0 i x)
    (block : Block 1 0 C L C H V W)
    (lo : C≤j) (hi : j≤C+L) (init : C≤i → x≤C+H)
    (prev : ∀ v, Track 1 0 i x C v → v≤C+H) :
    y≤C+V ∧ (j=C+L → y≤C+W) := by
  by_cases late : C≤i
  · exact block late hi (init late) tag p
  obtain ⟨v,a,b⟩ := p.cutAt (by omega : i≤C) lo
  exact block (Nat.le_refl _) hi (prev v a) (a.tagged tag) b

/-- At each scale use the six words before the final word. The end
    allowance at the preceding scale becomes the new initial floor. -/
private theorem descend {r : Nat} (law : Large) (hh : 8≤h) (hr : 7≤r) (level : r≤h)
    (early : i≤7^(h-1)) (small : x<7^(h-4)) (tag : Tagged 1 0 i x) :
    ∀ ⦃j y⦄, Track 1 0 i x j y → j+7^r≤7^h →
      y+686<7^h ∧ (j+7^r=7^h → r<h → y≤j+6*r) := by
  intro j y path time
  have big : 300*h+600<7^h := Reverse.growth R h (by omega)
  by_cases init : r=h
  · subst r
    have := path.time
    have := path.same (by omega)
    have t : 7^(h-4)≤7^(h-1) := R.pow_mono (by omega : h-4≤h-1)
    have eq : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    omega
  let A := 7^h-7^(r+1)
  have sub : 7^(r+1)≤7^h := R.pow_mono (by omega : r+1≤h)
  have eq : A+7*7^r=7^h := by unfold A;rw [← Nat.pow_succ'];omega
  have pos : 7^7≤7^r := R.pow_mono hr
  have div : 7^r ∣ A := Nat.dvd_sub (Nat.pow_dvd_pow _ level)
    (Nat.pow_dvd_pow _ (Nat.le_succ _))
  have margin : 6*r+6<7^(r-3) := by
    by_cases e : r=7
    · subst r;decide
    have : 300*(r-3)+600<7^(r-3) := Reverse.growth R _ (by omega)
    omega
  have family (t : Nat) (ht : t≤5) :
      Block 1 0 (A+t*7^r) (7^r) (A+t*7^r) (7^(r-3)-1) (2*7^r-687) (7^r+6*r) := by
    have := Nat.mul_le_mul_right (7^r) ht
    apply origin (h:=h) (by omega) (m:=r+1) (by rw [Nat.pow_succ'];omega)
      (Nat.dvd_add div (Nat.dvd_mul_left _ _)) (by omega) (by omega) (law r hr)
  have block := concat (r:=7^r) (by omega) family
  have prev := descend (r:=r+1) law hh (by omega) (by omega) early small tag
  by_cases old : j<A
  · exact ⟨(prev path (by unfold A at old;omega)).1,by omega⟩
  have start : A≤i → x≤A+(7^(r-3)-1) := by
    intro late
    by_cases first : r+1=h
    · rw [show h-4=r-3 by omega] at small;omega
    have pow : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    have : 7^(r+1)≤7^(h-1) := R.pow_mono (by omega : r+1≤h-1)
    unfold A at late;omega
  have endp (v : Nat) (p : Track 1 0 i x A v) : v≤A+(7^(r-3)-1) := by
    by_cases first : r+1=h
    · have := p.time
      have az : A=0 := by unfold A;rw [first,Nat.sub_self]
      have := p.same (by omega)
      rw [show h-4=r-3 by omega] at small;omega
    have e : A+7^(r+1)=7^h := Nat.sub_add_cancel sub
    have := (prev p (Nat.le_of_eq e)).2 e (by omega);omega
  have b := enter path tag block (by omega) (by omega) start endp
  omega
termination_by h-r
decreasing_by omega

private theorem lastWords {J : Nat} (law : Large) (hh : 8≤h)
    (early : i≤7^(h-1)) (small : x<7^(h-4)) (tag : Tagged 1 0 i x)
    (p : Track 1 0 i x j y) (stop : j≤J) (div : 343 ∣ J)
    (close : 7^h≤J+1029) (hi : J<7^h) :
    (y+686<7^h ∨ y≤J+58) ∧ (j=J → y+10≤J) := by
  let A := 7^h-7^7
  have pow : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have sm : 7^(h-4)≤7^(h-1) := R.pow_mono (by omega : h-4≤h-1)
  have large : 7^7≤7^(h-1) := R.pow_mono (by omega : 7≤h-1)
  have eq : A+7^7=7^h := by unfold A;omega
  have align : 343 ∣ A := Nat.dvd_sub (Nat.pow_dvd_pow 7 (by omega : 3≤h))
    (Nat.pow_dvd_pow 7 (by decide : 3≤7))
  have prev := descend (r:=7) law hh (by decide) (by omega) early small tag
  by_cases old : j<A
  · exact ⟨.inl (prev p (by omega)).1,by omega⟩
  let n := (J-A)/343-1
  have length : A+(n+1)*343=J := by unfold n;omega
  have family (t : Nat) (ht : t≤n) :
      Block 1 0 (A+t*343) 343 (A+t*343) 54 401 333 := by
    apply origin (h:=h) (by omega) (m:=7) (by omega) (n:=3)
      (Nat.dvd_add align (Nat.dvd_mul_left _ _)) (by decide) (by decide) short
  have block := concat (r:=343) (by omega) family
  have endp (v : Nat) (path : Track 1 0 i x A v) : v≤A+54 := by
    have := (prev path (Nat.le_of_eq eq)).2 eq (by omega);omega
  have b := enter p tag block (by omega) (by omega) (by intro;omega) endp
  omega

theorem approach (law : Large) (hh : 8≤h) (early : i≤7^(h-1)) (small : x<7^(h-4))
    (tag : Tagged 1 0 i x) (p : Track 1 0 i x j y) (lim : j+686≤7^h) :
    y<7^h ∧ (j+1029≤7^h → y+686<7^h) ∧ (j+686=7^h → y+696≤7^h) := by
  have div : 343 ∣ 7^h := Nat.pow_dvd_pow 7 (by omega : 3≤h)
  have big : 7^8≤7^h := R.pow_mono hh
  have b := lastWords law hh early small tag p (by omega : j≤7^h-686)
    (by omega) (by omega) (by omega)
  refine ⟨by omega,?_,by omega⟩
  intro stop
  have := lastWords law hh early small tag p (by omega : j≤7^h-1029)
    (by omega) (by omega) (by omega)
  omega

end Classification.Seven

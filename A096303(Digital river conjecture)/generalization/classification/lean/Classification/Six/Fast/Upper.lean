import Classification.Six.Fast.Short
import Classification.Six.Fast.Word

namespace Classification.Six.Fast

variable {h m i j x y C H V W L n : Nat}

def To (i x J V W : Nat) :=
  ∀ ⦃j y⦄, Track 4 0 i x j y → j≤J → y≤V ∧ (j=J → y≤W)

theorem extend {A B Z : Nat} (prev : To i x C A B)
    (tag : Tagged 2 4 0 i x) (next : Block 2 4 0 C L (6*C) H V W)
    (init : C≤i → x≤6*C+H) (le : B≤6*C+H) (low : A≤Z)
    (high : 6*C+V≤Z) (pos : 0<L) :
    To i x (C+L) Z (6*C+W) := by
  intro j y path time
  by_cases early : j<C
  · have := prev path (by omega);omega
  by_cases late : C≤i
  · have := next late time (init late) tag path;omega
  obtain ⟨v,p,q⟩ := path.cutAt (by omega : i≤C) (by omega)
  have := (prev p (Nat.le_refl _)).2 rfl
  have := next (Nat.le_refl _) time (by omega) (p.tagged tag) q
  omega

/-- Complement the row index below Q. The resulting digit deficit
    bounds every fresh entry across the position pivot 6C. -/
theorem inject (hh : 22≤h) (before : C<6^(h-1)) (near : 6^(h-1)≤C+6^m)
    {z : Nat} (low : z<6*C) : z+R.s z+4≤6*C+(5*m+8)+R.s C := by
  have pow : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : R.s z≤5*h := R.lowDigits h _ (by change _<6^h;omega)
  have a : R.s (6^(h-1)-1-C)+R.s C=5*(h-1) := R.complement _ C before
  have : R.s (6^(h-1)-1-C)≤5*m := R.lowDigits m _ (by
    change _<6^m
    have : 0<6^m := R.pow_pos _
    omega)
  omega

theorem origin (hh : 22≤h) (before : C<6^(h-1)) (near : 6^(h-1)≤C+6^m)
    (align : 6^n ∣ C) (pos : 1≤n) (room : 5*m+8≤H)
    (rule : Bound 2 4 0 (6^n) H V W) :
    Block 2 4 0 C (6^n) (6*C) H V W := by
  obtain ⟨q,eq⟩ := align
  rw [Nat.mul_comm] at eq
  have digit : R.s C=R.s q := by
    have g : R.s (q*6^n+0)=R.s q+R.s 0 := R.prefixSum q _ _ (R.pow_pos _)
    simpa only [Nat.add_zero,R.s_zero,← eq] using g
  have b : R.s (6*C)=R.s C := by
    have f : R.s (6*C+0)=R.s C+0 := R.digit C 0 R.pos
    simpa only [Nat.add_zero] using f
  have g : Block 2 4 0 (q*6^n) (6^n) (6*C) H V W := by
    apply translate pos _ _ rule
    · omega
    intro z hz;have := inject hh before near hz;omega
  rwa [← eq] at g

theorem descend {r : Nat} (law : Delay) (hh : 22≤h) (hr : 19≤r) (level : r≤h-1)
    (early : i≤2) (low : x≤5*h+3) (tag : Tagged 2 4 0 i x) :
    let J := 6^(h-1)-6^r
    To i x J (6*J+6^r) (6*J+(5*r+8)) := by
  intro J j y path time
  have big : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  by_cases init : r=h-1
  · subst r
    unfold J at *
    have := path.time
    have := path.same (by omega)
    omega
  let C := 6^(h-1)-6^(r+1)
  have sub : 6^(r+1)≤6^(h-1) := R.pow_mono (by omega : r+1≤h-1)
  have q : C+6*6^r=6^(h-1) := by unfold C;rw [← Nat.pow_succ'];omega
  have pos : 0<6^r := R.pow_pos _
  have div : 6^r ∣ C := Nat.dvd_sub (Nat.pow_dvd_pow _ level) (Nat.pow_dvd_pow _ (Nat.le_succ _))
  have family (t : Nat) (ht : t≤4) : Block 2 4 0 (C+t*6^r) (6^r) (6*C+t*(6*6^r))
      (5*r+13) (7*6^r-1) (6*6^r+(5*r+8)) := by
    have e : 6*C+t*(6*6^r)=6*(C+t*6^r) := by rw [Nat.mul_add,Nat.mul_left_comm t 6]
    rw [e]
    have a := Nat.mul_le_mul_right (6^r) ht
    apply origin hh (by omega) (m:=r+1) (by rw [Nat.pow_succ'];omega)
      (Nat.dvd_add div (Nat.dvd_mul_left _ _)) (by omega) (by omega) (word law hr)
  have block := concat (r:=6*6^r) (by omega) family
  have prev := descend (r:=r+1) law hh (by omega) (by omega) early low tag
  have enter : C≤i → x≤6*C+(5*r+13) := by
    intro le
    by_cases base : r+1=h-1
    · omega
    have a : 6^(r+1+1)≤6^(h-1) := R.pow_mono (by omega : r+1+1≤h-1)
    rw [Nat.pow_succ',Nat.pow_succ'] at a
    omega
  have e : J=C+(4+1)*6^r := by unfold J;omega
  have b := extend (Z:=6*J+6^r) prev tag block enter (by omega)
    (by change 6*C+6^(r+1)≤_;rw [Nat.pow_succ'];omega) (by omega) (by omega)
  have d := b path (by omega)
  omega
termination_by h-1-r
decreasing_by omega

end Classification.Six.Fast

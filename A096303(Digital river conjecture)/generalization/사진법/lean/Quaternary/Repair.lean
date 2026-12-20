import Quaternary.Carry
namespace Quaternary

theorem resetZero {k C : Nat} {v : Nat → Nat} (hk : 4 ≤ k) (hc : 4^k ≤ C)
    (a : Corner k C v) (j : Nat) (hj : j ≤ 5)
    (s1 : s j=2) (s2 : s (j+1)=3) (e : v (C+j)=C) : Restored k C v j := by
  have b : 4^4 ≤ 4^k := Nat.pow_le_pow_right (by decide) hk
  have f : F 0=0 := by simp [F,s_zero]
  obtain ⟨l,h⟩ := a.right j (by omega) 0 (by omega) e (by omega)
  have q := a.left (j+1) (by omega) 0 (by omega) (by omega) (by omega)
  exact prev j l (prev (j+1) q.1 (doneAt (j+1+1) (by omega) (by omega)))

theorem shortRight {k C : Nat} {v : Nat → Nat} (hk : 4 ≤ k) (hc : 4^k ≤ C)
    (a : Corner k C v) (e : v (C+2)=C+1) : Restored k C v 2 := by
  have b : 4^4 ≤ 4^k := Nat.pow_le_pow_right (by decide) hk
  have f : F 1=2 := by unfold F; rw [small 1 (by decide)]
  have u := small 2 (by decide)
  have w := small 3 (by decide)
  have d : s 4=1 := (s_mul_four 1).trans (small 1 (by decide))
  have d' : s 5=2 := by change s (4*1+1)=2;rw [s_mul_four_add_one,small 1 (by decide)]
  have d'' : s 6=3 := by change s (4*1+2)=3;rw [s_digit 1 2 (by decide),small 1 (by decide)]
  have f' : F 0=0 := by simp [F,s_zero]
  obtain ⟨safe,h⟩ := a.right 2 (by omega) 1 (by omega) e (by omega)
  rw [show 2+1=3 by rfl] at h
  obtain ⟨safe',h'⟩ := a.right 3 (by omega) 1 (by omega) (by omega) (by omega)
  rw [show 3+1=4 by rfl] at h'
  obtain ⟨safe'',h''⟩ := a.right 4 (by omega) 0 (by omega) (by omega) (by omega)
  rw [show 4+1=5 by rfl] at h''
  have last := resetZero hk hc a 5 (by omega) d' d'' (by omega)
  exact prev 2 safe (prev 3 safe' (prev 4 safe'' last))

theorem carryEnd {k p : Nat} {f v : Nat → Nat} (hk : 1 ≤ k) (g : Guard k f)
    (hp : s (p+1) = s p+1) {l : Nat} (hs : Follows v l) (C : Nat) (hl : l ≤ C) (hc : C = (p+1)*4^k)
    (hb : C ≤ v C + f 0) : Restored k C v 0 := by
  by_cases he : C ≤ v C
  · exact doneAt 0 (Nat.zero_le _) he
  have q := corner hp hs hl hc
  have c : 4^k ≤ C := by rw [hc,Nat.succ_mul];omega
  have p4 : 4^1 ≤ 4^k := Nat.pow_le_pow_right (by decide) hk
  let x := C-1-v C
  have hx : x < f 0 := by unfold x;omega
  have h1 : x < 4^k := Nat.lt_of_lt_of_le hx (g.width 0 (by omega))
  have h0 : F x+1+s 0 ≤ C+3*k := by
    have := s_le_of_lt_pow k x h1
    unfold F
    rw [s_zero]
    omega
  obtain ⟨l0,b⟩ := q.left 0 (by omega) x h1 (by change v C+1+x=C;unfold x;omega) h0
  rw [s_zero,show 0+1=1 by rfl] at b
  apply prev 0 l0
  by_cases good : C+1 ≤ v (C+1)
  · exact doneAt 1 (by omega) good
  obtain ⟨hy,hk',hz⟩ := g.after x hx (by omega)
  let y := F x-3*k
  change y+1 < 4^k at hy
  change 4 ≤ k ∨ 3*k ≤ F x ∧ F y+4 ≤ 3*k at hk'
  have e1 := small 1 (by decide)
  have e2 := small 2 (by decide)
  have e3 := small 3 (by decide)
  by_cases first : v (C+1)=C
  · have h4 : 4 ≤ k := by omega
    have f0 : F 0=0 := by simp [F,s_zero]
    obtain ⟨l,u⟩ := q.right 1 (by omega) 0 (by omega) first (by omega)
    rw [show 1+1=2 by rfl] at u
    exact prev 1 l (resetZero h4 c q 2 (by omega) e2 e3 (by omega))
  have t1 : v (C+1)+1+y=C := by unfold y;omega
  have t2 : F y+1+s 1 ≤ C+3*k := by
    have := s_le_of_lt_pow k y (by omega)
    unfold F;omega
  obtain ⟨l1,b1⟩ := q.left 1 (by omega) y (by omega) t1 t2
  rw [show 1+1=2 by rfl] at b1
  apply prev 1 l1
  by_cases second : C+2 ≤ v (C+2)
  · exact doneAt 2 (by omega) second
  have h4 : 4 ≤ k := by omega
  by_cases z : v (C+2)=C
  · exact resetZero h4 c q 2 (by omega) e2 e3 z
  by_cases w : v (C+2)=C+1
  · exact shortRight h4 c q w
  change 3*k < F y+2 → F y+1-3*k < 4^k ∧ F (F y+1-3*k)+6 ≤ 3*k at hz
  obtain ⟨a,d⟩ := hz (by omega)
  obtain ⟨l2,b2⟩ := q.left 2 (by omega) _ a (by omega) (by omega)
  rw [show 2+1=3 by rfl] at b2
  exact prev 2 l2 (doneAt 3 (by omega) (by omega))

end Quaternary

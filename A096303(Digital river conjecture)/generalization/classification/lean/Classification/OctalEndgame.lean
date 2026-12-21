import Classification.OctalBlocks

namespace Classification.Octal.Envelope

variable {a h G i j n x y : Nat}

theorem rightWeight {h k B : Nat} (low : 8^h≤B+8^k) (high : B<8^h) :
    7*h≤O.s B+7*k := by
  have g : O.s (8^h-1-B)+O.s B=7*h := O.complement h B high
  have : O.s (8^h-1-B)≤7*k := O.lowDigits k _ (by change _<8^k;omega)
  omega

/-- The translated excess across a position threshold pays at most
    the digit weight of the remaining distance to P, plus a. -/
theorem crossing {h k Q : Nat} (ha : a=1 ∨ a=2)
    (low : 8^h≤Q*8^k+8^(k+1)) (high : Q*8^k<8^h)
    {z : Nat} (hz : z<Q*8^k) : z+O.s z+a≤Q*8^k+(7*k+8)+O.s Q := by
  have s := rightWeight low high
  have d : O.s (Q*8^k+0)=O.s Q+O.s 0 := O.prefixSum Q k 0 (O.pow_pos _)
  rw [Nat.add_zero,O.s_zero,Nat.add_zero] at d
  have : O.s z≤7*h := O.lowDigits h z (by change _<8^h;omega)
  omega

/-- The last region is a string of ordinary 4096-words. -/
theorem highWord (ha : a=1 ∨ a=2) (align : 4096 ∣ G)
    (low : 8^h≤G+8^10) (high : G<8^h) :
    Block a a 0 G 4096 G 120 8191 4095 := by
  obtain ⟨q,e⟩ := align
  have g : O.s (q*4096+0)=O.s q+O.s 0 := O.prefixSum q 4 0 (by decide)
  rw [Nat.add_zero,O.s_zero,Nat.add_zero,Nat.mul_comm q,e.symm] at g
  have b := rightWeight low high
  have eq : G=q*8^4 := by change G=q*4096;omega
  rw [eq]
  apply translate (c':=a) (d':=0) _ _ (terminal ha)
  · rw [← eq,g];omega
  intro z hz
  rw [← eq] at hz ⊢
  have : O.s z≤7*h := O.lowDigits h z (by change _<8^h;omega)
  omega

theorem highStrip (ha : a=1 ∨ a=2) (align : 4096 ∣ G)
    (low : 8^h≤G+8^10) (high : G+n*4096<8^h) :
    Block a a 0 G ((n+1)*4096) G 120 (n*4096+8191) (n*4096+4095) := by
  apply concat (R:=4096) (by decide)
  intro t ht
  apply highWord (h:=h) ha
  · exact Nat.dvd_add align (Nat.dvd_mul_left _ _)
  · omega
  omega

def PrefixBound (h a i x : Nat) :=
  ∀ ⦃j y⦄, Track a 0 i x j y → j≤8^h-8^10 → y<8^h-8192 ∧ (j=8^h-8^10 → y≤8^h-8^10+120)

theorem endgame (ha : a=1 ∨ a=2) (hh : 11≤h) (start : i≤2)
    (initial : Tagged a a 0 i x) (b : PrefixBound h a i x) : Ascend.Upper h a i x := by
  have big : 8^11≤8^h := Nat.pow_le_pow_right (by decide : 0<8) hh
  let G := 8^h-8^10
  have align : 4096 ∣ G := Nat.dvd_sub
    (Nat.pow_dvd_pow 8 (by omega : 4≤h)) (by decide : 4096 ∣ 8^10)
  intro j y path time
  have p := fromPath path
  by_cases early : j≤G
  · have := b p early
    unfold G at *;omega
  have lo : 8^h≤G+8^10 := by unfold G;omega
  obtain ⟨z,t,v⟩ := p.cutAt (by unfold G;omega : i≤G) (by omega)
  have sz := (b t (Nat.le_refl _)).2 rfl
  have tag : Tagged a a 0 G z := t.tagged initial
  have last := highStrip (n:=262141) ha align lo (by unfold G;omega)
    (Nat.le_refl _) (by unfold G;omega) sz tag v
  refine ⟨by unfold G at *;omega,?_,fun e => ?_⟩
  · intro high
    by_cases ok : 8^h-8192≤j+4096
    · exact ok
    have prev := highStrip (n:=262140) ha align lo (by unfold G;omega)
      (Nat.le_refl _) (by unfold G;omega) sz tag v
    unfold G at *;omega
  have := last.2 (by unfold G;omega)
  unfold G at *;omega

end Classification.Octal.Envelope

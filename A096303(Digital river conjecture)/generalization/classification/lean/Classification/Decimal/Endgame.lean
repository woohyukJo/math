import Classification.Decimal.Track
import Classification.Decimal.Approach

namespace Classification.Decimal.Envelope

variable {h G i n x : Nat}

theorem rightWeight {h k B : Nat} (low : 10^h≤B+10^k) (high : B<10^h) :
    9*h≤D.s B+9*k := by
  have g : D.s (10^h-1-B)+D.s B=9*h := D.complement h B high
  have : D.s (10^h-1-B)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

/-- The translated excess across a position threshold pays at most
    the digit weight of the remaining distance to P, plus two. -/
theorem crossing {h k Q : Nat}
    (low : 10^h≤Q*10^k+10^(k+1)) (high : Q*10^k<10^h)
    {z : Nat} (hz : z<Q*10^k) : z+D.s z+2≤Q*10^k+(9*k+10)+D.s Q := by
  have s := rightWeight low high
  have d : D.s (Q*10^k+0)=D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at d
  have : D.s z≤9*h := D.lowDigits h z (by change _<10^h;omega)
  omega

/-- The last region is a string of ordinary 10000-words. -/
theorem highWord (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤G+10^8) (high : G<10^h) :
    Block 2 0 G 10000 G 240 19999 10000 := by
  obtain ⟨q,e⟩ := align
  have g : D.s (q*10000+0)=D.s q+D.s 0 := D.prefixSum q 4 0 (by decide)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,Nat.mul_comm q,e.symm] at g
  have b := rightWeight low high
  have eq : G=q*10^4 := by change G=q*10000;omega
  rw [eq]
  apply translate (c':=2) (d':=0) _ _ word
  · rw [← eq,g];omega
  intro z hz
  rw [← eq] at hz ⊢
  have : D.s z≤9*h := D.lowDigits h z (by change _<10^h;omega)
  omega

theorem highStrip (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤G+10^8) (high : G+n*10000<10^h) :
    Block 2 0 G ((n+1)*10000) G 240 (n*10000+19999) (n*10000+10000) := by
  apply concat (R:=10000) (by decide)
  intro t ht
  apply highWord (h:=h) word
  · exact Nat.dvd_add align (Nat.dvd_mul_left _ _)
  · omega
  omega

def PrefixBound (h i x : Nat) :=
  ∀ ⦃j y⦄, Track 2 0 i x j y → j≤10^h-10^8 → y<10^h ∧ (j=10^h-10^8 → y≤10^h-10^8+240)

theorem endgame (word : Bound 2 0 10000 240 19999 10000) (hh : 9≤h) (start : i≤2)
    (initial : Tagged 2 0 i x) (b : PrefixBound h i x) : Ascend.Upper h i x := by
  have big : 10^9≤10^h := Nat.pow_le_pow_right (by decide : 0<10) hh
  let G := 10^h-10^8
  have align : 10000 ∣ G := Nat.dvd_sub
    (Nat.pow_dvd_pow 10 (by omega : 4≤h)) (by decide : 10000 ∣ 10^8)
  intro j y path time
  have p := fromPath path
  by_cases early : j≤G
  · have := b p early
    unfold G at *;omega
  have lo : 10^h≤G+10^8 := by unfold G;omega
  obtain ⟨z,t,v⟩ := p.cutAt (by unfold G;omega : i≤G) (by omega)
  have sz := (b t (Nat.le_refl _)).2 rfl
  have tag : Tagged 2 0 G z := t.tagged initial
  have last := highStrip (n:=9998) word align lo (by unfold G;omega)
    (Nat.le_refl _) (by unfold G;omega) sz tag v
  refine ⟨by unfold G at *;omega,fun e => ?_⟩
  have := last.2 (by unfold G;omega)
  unfold G at *;omega

end Classification.Decimal.Envelope

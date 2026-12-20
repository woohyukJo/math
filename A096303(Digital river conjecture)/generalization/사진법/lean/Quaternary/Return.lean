import Quaternary.Repair
namespace Quaternary

theorem recover {k p : Nat} {f v : Nat → Nat} (hk : 1 ≤ k) (g : Guard k f)
    (hp : s (p+1) = s p+1) {start : Nat} (hs : Follows v start) (C : Nat) (hc : C = (p+1)*4^k)
    (j : Nat) (hj : j < 3*k) (t : Nat) (hl : start ≤ t) (ht : t+j = C)
    (hb : C ≤ v t + f j) :
    ∃ i, t ≤ i ∧ i ≤ C+4^k ∧ i ≤ v i ∧ Safe v t i := by
  induction j generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    exact carryEnd hk g hp hs C hl hc hb
  | succ j ih =>
    have hpw := Nat.pow_pos (by decide : 0 < 4) (n := k)
    by_cases he : t ≤ v t
    · exact ⟨t,by omega,by omega,he,fun i h h' => by omega⟩
    have w := g.width (j+1) hj
    have eq : C = p*4^k+4^k := by rw [hc,Nat.succ_mul]
    have d := leftDigits (p := p) (k := k) (t := v t) (by omega) (by omega)
    have a := leftDigits (p := p) (k := k) (t := t) (by omega) (by omega)
    rw [← hc] at d a
    rw [show C-1-t=j by omega] at a
    have b := g.step j hj (C-1-v t) (by omega)
    have hn := g.width j (by omega)
    have E : C + s t ≤ F (v t)+1 + f j := by unfold F at *; omega
    obtain ⟨i,l,r,u,h⟩ := ih (by omega) (t+1) (by omega) (by omega) (by rw [hs t hl]; omega)
    exact ⟨i,by omega,r,u,prepend (by omega) h⟩

def Guards := ∀ k, 1 ≤ k → ∃ f, Guard k f

theorem advanceCheckpoint (guards : Guards) {m d : Nat} (hd : d ≤ 3)
    {v : Nat → Nat} {start : Nat} (hs : Follows v start) (t : Nat) (hl : start ≤ t) (ht : t ≤ v t) (hv : v t < d*4^m) :
    ∃ i, t < i ∧ i ≤ d*4^m ∧ i ≤ v i ∧ Safe v t i := by
  have hsafe : s t ≤ F (v t)+1 := by have := s_le_self t; unfold F; omega
  by_cases h : t+1 ≤ v (t+1)
  · exact ⟨t+1,by omega,by omega,h,prepend hsafe (fun i l r => by omega)⟩
  have ht' : t < v t := by
    have b := hs t hl
    by_cases he : v t = t
    · unfold F at b; rw [he] at b; omega
    omega
  obtain ⟨k,p,lo,hi,r,w,hp,hs'⟩ := separate m d hd _ _ ht' hv
  let C := (p+1)*4^k
  let j := C-1-t
  have a := leftDigits lo hi
  have e : j + 2 + s j < 3*k := by
    have b := hs t hl
    unfold F at b
    unfold j C
    omega
  have hk : 1 ≤ k := by omega
  obtain ⟨f,g⟩ := guards k hk
  have b := g.inject j (by omega)
  have inj : C ≤ v (t+1)+f j := by
    rw [hs t hl]
    unfold F
    unfold j C at *
    omega
  obtain ⟨i,l,hc,u,h'⟩ := recover hk g hp hs C rfl j (by omega) (t+1) (by omega)
    (by unfold j C; omega) inj
  unfold C at hc
  exact ⟨i,by omega,by omega,u,prepend hsafe h'⟩

/-- A checkpoint forces an upper exit before any negative output.
    No upper-side estimates after a loss are needed. -/
theorem diagonalReturn (guards : Guards) {m d : Nat} (hd : d ≤ 3)
    {v : Nat → Nat} {start : Nat} (hs : Follows v start) (t : Nat) (hl : start ≤ t) (ht : t ≤ v t) (hb : t ≤ d*4^m) :
    ∃ i, t ≤ i ∧ i ≤ d*4^m ∧ d*4^m ≤ v i ∧ Safe v t i := by
  by_cases h : d*4^m ≤ v t
  · exact ⟨t,by omega,hb,h,fun i l r => by omega⟩
  obtain ⟨i,l,r,u,w⟩ := advanceCheckpoint guards hd hs t hl ht (by omega : v t < d*4^m)
  obtain ⟨j,a,b,c,g⟩ := diagonalReturn guards hd hs i (by omega) u r
  refine ⟨j,by omega,b,c,?_⟩
  intro z hz hz'
  by_cases he : z < i
  · exact w z hz he
  exact g z (by omega) hz'
termination_by d*4^m-t
decreasing_by omega

end Quaternary

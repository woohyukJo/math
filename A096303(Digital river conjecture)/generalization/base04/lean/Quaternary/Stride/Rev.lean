import Quaternary.Stride.Chunks
namespace Quaternary.Stride

def Comparison (b H Q : Nat) := ∃ f : Nat → Nat, ∀ i, H ≤ f i ∧ f i ≤ Q ∧
    ∀ x ≤ f (i+1), F x + b ≤ f i + rho i

theorem splitRhoDiv (i p : Nat) (hp : 1≤p) :
    rho i = s (i/L p)+rho (i%L p) := by
  have a := splitRho hp (Nat.mod_lt i (lenPos hp)) (i/L p)
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  exact a

theorem cost_mod {i p : Nat} (hp : 1≤p) (hi : L p ≤ i) : 1+rho (i%L p) ≤ rho i := by
  have a := splitRhoDiv i p hp
  have b := s_pos (i/L p) ((Nat.le_div_iff_mul_le (lenPos hp)).mpr (by simpa using hi))
  omega

theorem comparison {b H Q a x y : Nat}
    (ha : 1≤a) (l : Chunk b H Q 0 (L a) x y) (r : Chunk b H Q (L a) (L a) y y) :
    Comparison b H Q := by
  obtain ⟨g,hg,start,gr⟩ := r
  obtain ⟨w,hw,_,wl⟩ := l
  let N := L a
  have pos : 0<N := lenPos ha
  change g N=y at start
  refine ⟨fun i => if i<N then w i else g (N+i%N),?_⟩
  intro i
  dsimp only
  by_cases hi : i<N
  · have t := wl i (by omega) (by omega)
    rw [if_pos hi]
    refine ⟨t.1,t.2.1,?_⟩
    intro z hz
    apply t.2.2 _ _
    split at hz
    · exact hz
    have c : i+1=N := by omega
    rw [c,Nat.mod_self,Nat.add_zero,start] at hz
    rw [c,show w N=y by simpa [N] using hw]
    exact hz
  have m := Nat.mod_lt i pos
  have t := gr (N+i%N) (by omega) (by omega)
  rw [if_neg hi,if_neg (by omega : ¬i+1<N)]
  refine ⟨t.1,t.2.1,?_⟩
  intro z hz
  have eq : g (N+(i+1)%N) = g (N+i%N+1) := by
    by_cases e : i%N+1=N
    · rw [← Nat.mod_add_mod i N 1,e,Nat.mod_self,Nat.add_zero,start,Nat.add_assoc,e]
      exact hg.symm
    rw [← Nat.mod_add_mod i N 1,Nat.mod_eq_of_lt (by omega : i%N+1<N),Nat.add_assoc]
  rw [eq] at hz
  have c := cost_mod (i := i) (p := a) ha (by omega)
  have u := splitRho ha m 1
  rw [Nat.one_mul,small 1 (by decide)] at u
  have v := t.2.2 z hz
  unfold N at *
  omega

theorem revMono {b c X Y A B : Nat} (h : Comparison c A B)
    (l : b ≤ c) (x : X ≤ A) (y : B ≤ Y) : Comparison b X Y := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ⟨Nat.le_trans x (hf i).1,Nat.le_trans (hf i).2.1 y,?_⟩⟩
  intro z hz
  have := (hf i).2.2 z hz
  omega
end Quaternary.Stride

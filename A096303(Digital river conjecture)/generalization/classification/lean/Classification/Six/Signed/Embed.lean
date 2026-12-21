import Classification.Six.Signed.Copy
import Classification.Six.Signed.Tail

namespace Classification.Six.Signed

variable {k d K e V B : Nat} {y : Nat → Int}

theorem fit (hk : 259≤k) (hd : d=1 ∨ d=5) :
    d*6^(k-1)+U (5*k-1)<6^k ∧ W (5*k-1)<6^k := by
  have e : 6^k=6*6^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]
  have u : U (5*k-1)<6^(k-1) := R.powStrict (by omega : (5*k-1)/10<k-1)
  exact ⟨by rcases hd with rfl|rfl <;> omega,R.powStrict (by omega : (5*k-1)/25<k)⟩

def localY (k d : Nat) (y : Nat → Int) (t : Nat) :=
  y (d*6^(k-1)+t)-(d*6^k:Nat)

/-- The same terminal value at the smaller scale gives the same
    value at the end of the embedded copy. -/
theorem embed (hk : 259≤k) (hd : d=1 ∨ d=5) (lim : 6^k≤B)
    (g : Frame K e (d*6^k) V B y) (cap : V≤W (5*k-1))
    (low : ∀ t<6^k, (d*6^k:Nat)≤y t+(W (5*k-1):Nat)) :
    Input (5*k-1) 0 1 (localY k d y (U (5*k-1))) ∧
    y (d*6^(k-1))=(d*6^k:Nat)+run (5*k-1) 0 0 (U (5*k-1))
      (localY k d y (U (5*k-1))) := by
  obtain ⟨room,size⟩ := fit hk hd
  have small (t : Nat) (ht : t≤U (5*k-1)) : (localY k d y t).natAbs≤W (5*k-1) := by
    have := low (d*6^(k-1)+t) (by omega)
    have := g.high (d*6^(k-1)+t) (by omega)
    unfold localY;omega
  have id (t : Nat) : y (d*6^(k-1)+t)=(d*6^k:Nat)+localY k d y t := by
    unfold localY;omega
  constructor
  · refine ⟨small _ (Nat.le_refl _),?_⟩
    rw [← copyPhase (by omega : 3≤k) d,← id]
    exact g.stamp _ (by omega)
  suffices pass : ∀ t≤U (5*k-1), y (d*6^(k-1))=(d*6^k:Nat)+
      run (5*k-1) 0 0 t (localY k d y t) from pass _ (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro;rw [run];exact id 0
  | succ t ih =>
    intro ht
    have := small _ ht
    have h := g.tick (d*6^(k-1)+t) (by omega)
    rw [Nat.add_assoc,id (t+1),copyStep (by omega) hd (by omega) (by
      have : U (5*k-1)<6^(k-1) := R.powStrict (by omega : (5*k-1)/10<k-1)
      omega) (by omega) (by omega)] at h
    have eq : step (5*k-1) 0 0 (t+1) (localY k d y (t+1))=localY k d y t := by
      have := id t
      omega
    rw [run,eq]
    exact ih (by omega)

end Classification.Six.Signed

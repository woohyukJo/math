import Classification.Six.Signed.Upper
import Classification.Six.Signed.Lower

namespace Classification.Six.Signed

/-- All clocks used after the initial contraction. V bounds the
    positive excess over the reference height T. -/
structure Frame (K e T V B : Nat) (y : Nat → Int) : Prop where
  tick : ∀ t<B, y t=step K e 0 (t+1) (y (t+1))
  stamp : ∀ t≤B, phase 0 t (y t)=1
  low : ∀ t≤B, -(R.s t:Int)≤y t
  high : ∀ t≤B, y t≤((T+V:Nat):Int)

variable {K e T V B : Nat} {x z : Int} {y : Nat → Int}

theorem Frame.segment (g : Frame K e T V B y) {t u : Nat}
    (lo : u≤t) (hi : t≤B) : Path K e 0 t (y t) u (y u) := by
  induction t with
  | zero => rw [show u=0 by omega];exact .refl _ _
  | succ t ih =>
    by_cases endAt : u=t+1
    · rw [endAt];exact .refl _ _
    apply Path.next
    rw [← g.tick t hi]
    exact ih (by omega) (by omega)

theorem frame (big : 1294≤K) (he : e≤1) (ok : (K+1)%5=e%5)
    (room : B<6^(K/10-1)) (input : Input K 0 1 x)
    (cap : ∀ {t u : Nat} {a b : Int}, a<(K:Int) → Path K e 0 t a u b →
      b≤((T+V:Nat):Int)) :
    ∃ y, Frame K e T V B y ∧ ∀ t≤B, run K e 0 (U K) x=run K e 0 t (y t) := by
  obtain ⟨j,w,clock,size,low,high,r⟩ := initial big he input.1
  have ex (t : Nat) : ∃ z, Path K e 0 j w (min t j) z := descend _ _ _ _ (Nat.min_le_right _ _)
  let y (t : Nat) := Classical.choose (ex t)
  have path (t : Nat) (ht : t≤B) : Path K e 0 j w t (y t) := by
    have q := Classical.choose_spec (ex t)
    change Path K e 0 j w (min t j) (y t) at q
    rwa [Nat.min_eq_left (by omega : t≤j)] at q
  refine ⟨y,⟨?_,?_,?_,?_⟩,fun t ht => (r.trans (path t ht)).output⟩
  · intro t lt
    exact (path t (by omega)).unique ((path (t+1) lt).trans (.one _ _ _ _ _))
  · intro t ht
    exact ((r.trans (path t ht)).preserve ok).trans input.2
  · intro t ht
    exact edgeOne big he size low (path t ht) (by omega)
  · exact fun t ht => cap high (path t ht)

end Classification.Six.Signed

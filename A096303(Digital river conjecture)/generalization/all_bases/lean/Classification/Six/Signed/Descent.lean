import Classification.Six.Signed.Embed

namespace Classification.Six.Signed

def Entry (k d : Nat) (y : Nat → Int) :=
  y (6^k) = -1 ∨ (d*6^k:Nat)≤y (6^k)+(6^(k/10):Nat)+1

/-- One descent theorem for both kinds of scale change. The word
    argument gives the entry estimate at clock 6^k. -/
theorem descent {k d K e V B : Nat}
    (hk : 259≤k) (hd : d=1 ∨ d=5) (he : e≤1) (ok : (K+1)%5=e%5)
    (big : 1294≤K) (par : d*6^k≤K+2)
    (lim : 6^k≤B) (room : B<6^(K/10-1)) (size : V≤W (5*k-1))
    (cap : ∀ {t u : Nat} {a b : Int}, a<(K:Int) → Path K e 0 t a u b →
      b≤((d*6^k+V:Nat):Int))
    (word : ∀ {y}, Frame K e (d*6^k) V B y → Entry k d y)
    (prev : Same (5*k-1) 0 0 1) :
    Same K e 0 1 := by
  intro x z inX inZ
  obtain ⟨a,ga,pa⟩ := frame big he ok room inX cap
  obtain ⟨b,gb,pb⟩ := frame big he ok room inZ cap
  obtain ⟨xa,ea⟩ := embed hk hd lim ga size (tail hk hd he par lim ga (word ga))
  obtain ⟨xb,eb⟩ := embed hk hd lim gb size (tail hk hd he par lim gb (word gb))
  have room' := (fit hk hd).1
  have le : d*6^(k-1)≤B := by omega
  rw [pa _ le,pb _ le,ea,eb,prev _ _ xa xb]

end Classification.Six.Signed

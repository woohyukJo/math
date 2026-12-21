import Classification.Six.Fast.Word

namespace Classification.Six.Unit

def Delay (a : Nat) := ∀ {r i j x y : Nat}, 30≤r → x≤25*r+100 → j≤6^(r-1)+6^(r-6) →
  Tagged a a 0 i x → Track a 0 i x j y → y<6^r

variable {a r i j x y : Nat}

theorem parameters (hr : 30≤r) :
    ∃ p≥2, 25*r+100≤6^p ∧ 2*height p+7≤r := by
  by_cases sm : r<100
  · exact ⟨5,by decide,by omega,by rw [show height 5=7 by decide];omega⟩
  let p := r/5
  have := heightFit p
  have : 300*p+600<6^p := Reverse.growth R _ (by unfold p;omega)
  exact ⟨p,by unfold p;omega,by unfold p at *;omega,by unfold p at *;omega⟩

/-- After the delay window, each remaining clock prefix has
    digit sum at least two. The excess above 6^r thus has
    coefficient at most a-1. -/
theorem raw (ha : a=1 ∨ a=2) (law : Delay a) (hr : 30≤r) {p : Nat} (hp : 2≤p)
    (room : 25*r+100≤6^p) (len : 2*height p+7≤r)
    (time : j≤6^r) (small : x≤25*r+100) (tag : Tagged a a 0 i x)
    (path : Track a 0 i x j y) : y≤6^r+2*6^(height p) := by
  have big : 300*r+600<6^r := Reverse.growth R _ (by omega)
  have cut : 6^5+1<6^(r-(r-6)) := by rw [show r-(r-6)=6 by omega];decide
  have kind : Kind a (a-1) := by unfold Kind;omega
  have g := suffix (B:=6^r) (c:=a) (d:=0) (by omega : 1≤r-6)
    (by omega : r-6≤r) cut (by
      intro v hv
      have : R.s v≤5*r := R.lowDigits _ _ hv
      omega) (by
      intro t ht lt
      rw [show r-(r-6)=6 by omega] at lt
      have := charge (m:=5) ht lt
      rw [show R.s (6^r)=1 from R.powSum _];omega)
    (longFloor kind hp (by omega : 2*height p+1≤r-6))
  rw [Nat.succ_mul,← Nat.pow_add,show 5+(r-6)=r-1 by omega] at g
  exact peak (by omega) time tag path (fun _ _ q b => Nat.le_of_lt (law hr small b tag q)) g

theorem word (ha : a=1 ∨ a=2) (law : Delay a) (hr : 30≤r) :
    Bound a a 0 (6^r) (25*r+100) (2*6^r-1) (6^r+(5*r+8)) := by
  obtain ⟨p,hp,room,len⟩ := parameters hr
  have big : 300*r+600<6^r := Reverse.growth R _ (by omega)
  have size : 2*6^(height p)<6^r := R.double (by omega : height p<r)
  intro i j x y time small tag path
  refine ⟨by have := raw ha law hr hp room len time small tag path;omega,?_⟩
  intro endAt
  subst j
  apply drain (V:=2*6^(height p)) (H:=25*r+100) (by omega)
    (fun ⦃_ _ _ _⦄ t u g q => raw ha law hr hp room len t u g q) _ small tag path
  intro t v z lt late bound high step
  by_cases below : v<6^r
  · have : R.s v≤5*r := R.lowDigits _ _ below
    omega
  have := heightFit p
  have low := twoDigits (by omega : 1≤height p)
    (by omega : v-6^r≤2*6^(height p))
  have sub := R.subadd (6^r) (v-6^r)
  rw [Nat.add_sub_of_le (by omega : 6^r≤v),show R.s (6^r)=1 from R.powSum _] at sub
  have cost : R.s (6^r-1-t)+R.s t=5*r := R.complement _ _ lt
  have upper := twoDigits (by omega : 1≤height p) (by omega : 6^r-1-t≤2*6^(height p))
  omega

end Classification.Six.Unit

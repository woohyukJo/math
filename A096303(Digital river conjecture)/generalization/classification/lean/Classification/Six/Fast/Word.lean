import Classification.Six.Cell.Delay
import Classification.Six.Late

namespace Classification.Six.Fast

/-- The cost input to the first-passage argument. -/
def Delay := ∀ {r i j x y : Nat}, 19≤r → x≤5*r+13 → j≤19*6^(r-2) →
    Tagged 2 4 0 i x → Track 4 0 i x j y → y<6^(r+1)

theorem delay : Delay := by
  intro r i j x y hr low time tag path
  have big : 300*(r-2)+600<6^(r-2) := Reverse.growth R _ (by omega)
  have h := Cell.early (by omega : 4≤r-3) (by rw [show r-3+1=r-2 by omega];omega : x<6^(r-3+1))
    (by rwa [show r-3+1=r-2 by omega] : j≤19*6^(r-3+1)) tag path
  rwa [show 4+(r-3)=r+1 by omega] at h

variable {r i j x y : Nat}

theorem parameters (hr : 19≤r) :
    ∃ p≥2, 5*r+13≤6^p ∧ 2*height p+3≤r := by
  by_cases sm : r<100
  · exact ⟨4,by decide,by omega,by rw [show height 4=6 by decide];omega⟩
  let p := r/5
  have := heightFit p
  have : 300*p+600<6^p := Reverse.growth R _ (by unfold p;omega)
  exact ⟨p,by unfold p;omega,by unfold p at *;omega,by unfold p at *;omega⟩

theorem tailCost {q : Nat} (lo : 19≤q) (hi : q<36) : 4≤R.s q := by
  rw [digEq q (by omega)]
  unfold dig;omega

theorem raw (hr : 19≤r) {p : Nat} (hp : 2≤p)
    (room : 5*r+13≤6^p) (len : 2*height p+3≤r)
    (time : j≤6^r) (small : x≤5*r+13) (tag : Tagged 2 4 0 i x)
    (path : Track 4 0 i x j y) : y≤6^(r+1)+2*6^(height p) := by
  have big : 300*r+600<6^r := Reverse.growth R _ (by omega)
  have cut : 19<6^(r-(r-2)) := by rw [show r-(r-2)=2 by omega];decide
  have kind : Kind 2 1 := by unfold Kind;decide
  have g := suffix (B:=6^(r+1)) (c:=4) (d:=0) (by omega : 1≤r-2)
    (by omega : r-2≤r) cut (by
      intro v hv
      have : R.s v≤5*(r+1) := R.lowDigits _ _ hv
      omega) (by
      intro t ht lt
      rw [show r-(r-2)=2 by omega] at lt
      have := tailCost ht lt
      rw [show R.s (6^(r+1))=1 from R.powSum _];omega)
    (longFloor kind hp (by omega : 2*height p+1≤r-2))
  have : 6^r≤6^(r+1) := R.pow_mono (Nat.le_succ _)
  exact peak (by omega) time tag path (fun _ _ a b => Nat.le_of_lt (delay hr small b tag a)) g

theorem word (hr : 19≤r) :
    Bound 2 4 0 (6^r) (5*r+13) (7*6^r-1) (6*6^r+(5*r+8)) := by
  obtain ⟨p,hp,room,len⟩ := parameters hr
  have big : 300*r+600<6^r := Reverse.growth R _ (by omega)
  have size : 2*6^(height p)<6^r := R.double (by omega : height p<r)
  have e : 6^(r+1)=6*6^r := Nat.pow_succ'
  intro i j x y time small tag path
  refine ⟨by have := raw hr hp room len time small tag path;omega,?_⟩
  intro endAt
  subst j
  rw [← e]
  apply drain (V:=2*6^(height p)) (H:=5*r+13) (by omega) (fun ⦃_ _ _ _⦄ t a g q => raw hr hp room len t a g q) _ small tag path
  intro t v z lt late bound high step
  by_cases below : v<6^(r+1)
  · have : R.s v≤5*(r+1) := R.lowDigits _ _ below
    omega
  have := heightFit p
  have low := twoDigits (by omega : 1≤height p)
    (by omega : v-6^(r+1)≤2*6^(height p))
  have sub := R.subadd (6^(r+1)) (v-6^(r+1))
  rw [Nat.add_sub_of_le (by omega : 6^(r+1)≤v),show R.s (6^(r+1))=1 from R.powSum _] at sub
  have cost : R.s (6^r-1-t)+R.s t=5*r := R.complement _ _ lt
  have upper := twoDigits (by omega : 1≤height p) (by omega : 6^r-1-t≤2*6^(height p))
  omega

end Classification.Six.Fast

import Classification.Seven.Late.Defs

namespace Classification.Seven.Late

/-- For the two smallest scales only inputs below the checkpoint
    need to be propagated. -/
private def search : Nat → Nat → Nat → Bool
  | 0,i,x => decide (i+1≤x+2)
  | n+1,i,x =>
    let v := x+dig x+2
    decide (i+1≤x+2) || (decide (dig i≤v) && search n (i+1) (v-dig i))

private theorem searchCheck : [7,8,49,50].all (fun i =>
    (List.range 50).all fun x =>
      !(decide (phase 2 0 i x=2 ∨ phase 2 0 i x=4)) || search 80 i x)=true := by
  decide +kernel

private theorem searchSound {i x n : Nat} (time : i+n≤343) (g : search n i x=true) :
    ∃ t y, t≤343 ∧ t+1≤y+2 ∧ Path 2 i x t y := by
  induction n generalizing i x with
  | zero =>
    rw [search,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,g,.refl _ _⟩
  | succ n ih =>
    by_cases hit : i+1≤x+2
    · exact ⟨i,x,by omega,hit,.refl _ _⟩
    simp only [search,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left hit
    obtain ⟨t,y,stop,high,p⟩ := ih (by omega) next
    refine ⟨t,y,stop,high,.step ?_ p⟩
    rw [digEq i (by omega),digEq x (by omega)];omega

theorem small {m j x : Nat} (hm : m=1 ∨ m=2) (time : j≤1) (tag : Tagged 2 0 (7^m+j) x) :
    ∃ t y, t≤7^(m+2) ∧ t+1≤y+2 ∧ Path 2 (7^m+j) x t y := by
  have hi : 343≤7^(m+2) := R.pow_mono (by omega : 3≤m+2)
  have cases : 7^m+j∈[7,8,49,50] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases hm with rfl|rfl <;> omega
  have bound : 7^m+j≤50 := by rcases hm with rfl|rfl <;> omega
  by_cases high : 7^m+j+1≤x+2
  · exact ⟨_,_,by omega,high,.refl _ _⟩
  have check := List.all_eq_true.mp (List.all_eq_true.mp searchCheck _ cases) x
    (List.mem_range.mpr (by omega))
  unfold Tagged at tag
  rw [decide_eq_true tag] at check
  obtain ⟨t,y,stop,h,p⟩ := searchSound (i:=7^m+j) (x:=x) (n:=80) (by omega) check
  exact ⟨t,y,by omega,h,p⟩

private def lagTest : Nat → Nat → Nat → Bool
  | 0,j,x => decide (j≤x)
  | n+1,j,x =>
    let v := x+dig x+1
    decide (j≤x) || (if v<dig j then decide (dig j≤v+5)
      else lagTest n (j+1) (v-dig j))

private theorem lagCheck : (List.range 11).all (fun j =>
    (List.range j).all fun x =>
      !(decide (phase 1 0 j x=2 ∨ phase 1 0 j x=4)) || lagTest (23-j) j x)=true := by
  decide +kernel

private theorem shifted {m i : Nat} (hm : 3≤m) (hi : i≤24) :
    R.s (7^m+i)=1+dig i := by
  have large : 343≤7^m := R.pow_mono hm
  have d : R.s (1*7^m+i)=R.s 1+R.s i := R.prefixSum 1 m i (by change i<7^m;omega)
  rw [Nat.one_mul,R.small 1 (by decide),digEq i (by omega)] at d
  exact d

private theorem bounce {m e j : Nat} {z : Int} (hm : 7≤m) (he : e≤1)
    (time : j≤23) (low : -5≤z) (neg : z<0) :
    ∃ y : Nat, j+1≤y ∧ Run (m+2) e (7^m+j) z (7^m+(j+1)) y := by
  let w := step (m+2) e (7^m+j) z
  have sz : 343≤7^(m+2) := R.pow_mono (by omega : 3≤m+2)
  have d := shifted (by omega : 3≤m) (by omega : j+e≤24)
  have fee : dig (j+e)≤9 := by unfold dig;omega
  have eq : w=z+(6*(m+2):Nat)+1+e-R.s (-1-z).toNat-R.s (7^m+(j+e)) := by
    unfold w;rw [step,if_neg (by omega),Nat.add_assoc]
  rw [d,R.small (-1-z).toNat (by change _<7;omega)] at eq
  refine ⟨w.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤w)]
  exact .next (by omega) (.refl _ _)

private theorem lagSound {m e j x n : Nat} (hm : 7≤m) (he : e≤1)
    (time : j+n=23) (check : lagTest n j x=true) :
    ∃ t y : Nat, t≤24 ∧ t≤y ∧ Run (m+2) e (7^m+j) x (7^m+t) y := by
  induction n generalizing j x with
  | zero =>
    rw [lagTest,decide_eq_true_eq] at check
    exact ⟨j,x,by omega,check,.refl _ _⟩
  | succ n ih =>
    by_cases top : j≤x
    · exact ⟨j,x,by omega,top,.refl _ _⟩
    have d := shifted (by omega : 3≤m) (by omega : j≤24)
    have safe : -((7^(m+2):Nat):Int)≤(x:Int) := by have := Int.ofNat_nonneg (7^(m+2));omega
    let z := step (m+2) e (7^m+j) x
    have eq : z=(x:Int)+dig x+1-dig j := by
      unfold z
      rw [step,if_pos (by omega),Int.toNat_ofNat,d,digEq x (by omega)];omega
    simp only [lagTest,Bool.or_eq_true,decide_eq_true_eq] at check
    have rest := check.resolve_left top
    split at rest
    next neg =>
      rw [decide_eq_true_eq] at rest
      obtain ⟨y,high,p⟩ := bounce (z:=z) hm he (by omega : j+1≤23) (by omega) (by omega)
      exact ⟨j+1+1,y,by omega,high,.next safe p⟩
    next ok =>
      obtain ⟨t,y,h,b,p⟩ := ih (by omega) rest
      refine ⟨t,y,h,b,.next safe ?_⟩
      change Run _ _ _ z _ _
      rw [show z=((x+dig x+1-dig j:Nat):Int) by omega]
      exact p

/-- A local checkpoint or a negative value is reached by 23. In
    the latter case one more step returns to a checkpoint. -/
theorem repair {m e j x : Nat} (hm : 3≤m) (he : e≤1) (time : j≤10)
    (early : m≤6 → j≤1) (tag : Tagged 2 0 (7^m+j) x) :
    ∃ t y : Nat, t≤24 ∧ t≤y ∧ Run (m+2) e (7^m+j) x (7^m+t) y := by
  by_cases high : j≤x
  · exact ⟨j,x,by omega,high,.refl _ _⟩
  have localTag : Tagged 1 0 j x := by
    have := power m
    unfold Tagged phase at tag ⊢
    omega
  have big : 7≤m := by unfold Tagged phase at localTag;omega
  have g := List.all_eq_true.mp (List.all_eq_true.mp lagCheck j (List.mem_range.mpr (by omega)))
    x (List.mem_range.mpr (by omega))
  unfold Tagged at localTag
  rw [decide_eq_true localTag] at g
  exact lagSound big he (by omega : j+(23-j)=23) g

end Classification.Seven.Late

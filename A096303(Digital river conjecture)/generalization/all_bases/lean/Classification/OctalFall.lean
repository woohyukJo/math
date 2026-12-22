import Classification.OctalCeiling

namespace Classification.Octal.Ascend

variable {C K c i x y j n m V N : Nat} {f : Nat → Nat}

def Return (C c limit i x : Nat) :=
  ∃ j y, i<j ∧ j≤C+limit ∧ C≤y ∧ Path c i x j y

theorem clearSmall {t : Nat} (bd : Boundary C K) (hk : 14≤K) (hc : 1≤c)
    (g : Clears K t V n) (time : t+n≤64) (le : x≤V) :
    Return C c (t+n) (C+t) (C-1-x) := by
  have room := bd.room hk
  induction g generalizing x with
  | @done t v small drop =>
    have := roofBound le small
    have := bd.below hk x (by omega)
    let z := C-1-x+O.s (C-1-x)+c-O.s (C+t)
    have up := bd.above t (by omega)
    refine ⟨C+t+1,z,by omega,by omega,by unfold z;omega,.step ?_ (.refl _ _)⟩
    unfold z;omega
  | @step t v w n small drop rest ih =>
    have low : w<64 := by cases rest <;> assumption
    have := roofBound le small
    have := bd.below hk x (by omega)
    let z := C-1-x+O.s (C-1-x)+c-O.s (C+t)
    have up := bd.above t (by omega)
    have eq : z+O.s (C+t)=C-1-x+O.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤z
    · exact ⟨C+t+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨j,y,prog,lim,ok,path⟩ := ih (x:=C-1-z) (by omega) (by omega)
    rw [show C-1-(C-1-z)=z by omega] at path
    exact ⟨j,y,by omega,by omega,ok,.step eq path⟩

/-- Complementation on the full word behind an aligned boundary. -/
theorem leftDigits (align : 8^m ∣ C) (pos : 0<C) (small : x<8^m) :
    O.s (C-1-x)+O.s x=O.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C=(q-1)*8^m+8^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r<8^m) : O.s (C-1-r)+O.s r=O.s (q-1)+7*m := by
    have t : O.s (8^m-1-r)+O.s r=7*m := O.complement m r hr
    have f : O.s ((q-1)*8^m+(8^m-1-r))=O.s (q-1)+O.s (8^m-1-r) :=
      O.prefixSum (q-1) m _ (by change _<8^m;omega)
    rw [show C-1-r=(q-1)*8^m+(8^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

/-- Once the distance is below a boundary, use its decreasing
    clock until the next hit or invoke the post-boundary estimate. -/
theorem waitBelow (hc : 1≤c) (room : V<C) (fit : V<N)
    (left : ∀ r<N, O.s (C-1-r)+O.s r=O.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r≤V, Return C c n C (C-1-r))
    (time : i+j=C) (small : j≤N) (le : x≤f j) :
    Return C c n i (C-1-x) := by
  induction j generalizing x i with
  | zero =>
    rw [Nat.add_zero] at time
    rw [time]
    exact post _ (Nat.le_trans le (cap.bound _ small))
  | succ j ih =>
    have h := cap.stay j small x le
    have bx := cap.bound _ small
    have bj := cap.bound j (by omega)
    have g := left x (by omega)
    have e := left j small
    rw [show C-1-j=i by omega] at e
    let z := C-1-x+O.s (C-1-x)+c-O.s i
    have eq : z+O.s i=C-1-x+O.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤z
    · exact ⟨i+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨k,y,prog,lim,ok,path⟩ := ih (i:=i+1) (x:=C-1-z) (by omega) (by omega) (by omega)
    rw [show C-1-(C-1-z)=z by omega] at path
    exact ⟨k,y,by omega,lim,ok,.step eq path⟩

theorem fall (hc : 1≤c) (room : V<C) (fit : V<N)
    (left : ∀ r<N, O.s (C-1-r)+O.s r=O.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r≤V, Return C c n C (C-1-r))
    (drop : O.s (C-1)+1=O.s C+K)
    (time : i+1+j=C) (small : j<N) (high : C≤x) (digitBound : O.s C≤O.s x) :
    Return C c n i x := by
  have e := left j small
  rw [show C-1-j=i by omega] at e
  have := cap.fall j small
  have := cap.bound j (by omega)
  let z := x+O.s x+c-O.s i
  have eq : z+O.s i=x+O.s x+c := by unfold z;omega
  by_cases ok : C≤z
  · exact ⟨i+1,z,by omega,by omega,ok,.step eq (.refl _ _)⟩
  obtain ⟨k,y,prog,lim,top,path⟩ := waitBelow hc room fit left cap post time
    (Nat.le_of_lt small) (x:=C-1-z) (by omega)
  rw [show C-1-(C-1-z)=z by omega] at path
  exact ⟨k,y,by omega,lim,top,.step eq path⟩

theorem smallFall (hc : 1≤c) (order : m=2 ∨ m=3)
    (align : 8^m ∣ C) (drop : O.s (C-1)+1=O.s C+7*m)
    (time : i+1+j=C) (small : j<8^m) (high : C≤x) (digitBound : O.s C≤O.s x) :
    Return C c (if m=2 then 3 else 5) i x := by
  have pos : 0<C := by omega
  have sz := Nat.le_of_dvd pos align
  rcases order with rfl|rfl
  · obtain ⟨f,g⟩ := smallOrders.1
    have bd := boundary align pos drop
    change 64≤C at sz
    exact fall hc (by omega : 18<C) (by decide) (fun _ h => leftDigits align pos h)
      g (fun _ h => clearSmall bd (by decide) hc clear14 (by decide) h) drop time small high digitBound
  obtain ⟨f,g⟩ := smallOrders.2
  have a : 64 ∣ C := Nat.dvd_trans (by decide : 64 ∣ 8^3) align
  have bd := boundary a pos drop
  change 512≤C at sz
  exact fall hc (by omega : 49<C) (by decide) (fun _ h => leftDigits align pos h)
    g (fun _ h => clearSmall bd (by decide) hc clear21 (by decide) h) drop time small high digitBound

end Classification.Octal.Ascend

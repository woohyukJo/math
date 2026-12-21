import Classification.Decimal.Path

namespace Classification.Decimal.Ascend

/-- A ceiling for x+s(x) on the interval [0,v] for v<100.
    A completed lower decimal row contributes at most 11*(v/10)+7. -/
def roof (v : Nat) := 11*(v/10)+max (if v<10 then 0 else 7) (2*(v%10))

theorem roofBound {x v : Nat} (le : x≤v) (small : v<100) :
    x+D.s x≤roof v := by
  rw [digit (by omega : x<100)]
  unfold roof sum
  by_cases h : x/10=v/10 <;> split <;> omega

/-- Charge the clock digit at the falling input, before permitting
    a fresh deficit. The ordinary continuation pays the same cost. -/
def scan (K V : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | j+1,y =>
    decide (y≤V) && scan K V j (max (K-2) (roof y) - (2+dig j))

structure Ceiling (K N V : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i≤N, f i≤V
  fall : ∀ i<N, K≤f i+4+D.s i
  stay : ∀ i<N, ∀ r≤f (i+1), r+D.s r≤f i+2+D.s i

theorem scanSound {K N V y : Nat} (small : V<100) (len : N≤1000)
    (g : scan K V N y=true) : ∃ f, Ceiling K N V f ∧ f N=y := by
  induction N generalizing y with
  | zero =>
    rw [scan] at g
    exact ⟨fun _ => y,⟨fun _ _ => of_decide_eq_true g,by intro;omega,by intro;omega⟩,rfl⟩
  | succ j ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨f,h,e⟩ := ih (by omega) g.2
    let F := fun i => if i≤j then f i else y
    refine ⟨F,⟨?_,?_,?_⟩,by unfold F;rw [if_neg (by omega)]⟩
    · intro i hi
      unfold F;split
      next a => exact h.bound i a
      exact g.1
    · intro i hi
      rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
      by_cases eq : i=j
      · subst i
        rw [digEq j (by omega)]
        omega
      exact h.fall i (by omega)
    intro i hi r hr
    rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i=j
    · subst i
      rw [show F (j+1)=y by unfold F;rw [if_neg (by omega)]] at hr
      have := roofBound hr (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]] at hr
    exact h.stay i (by omega) r hr

set_option maxRecDepth 4096 in
theorem smallOrders : (∃ f, Ceiling 18 100 21 f) ∧ (∃ f, Ceiling 27 1000 58 f) := by
  obtain ⟨f,h,_⟩ := scanSound (by decide : 21<100) (by decide : 100≤1000)
    (by decide +kernel : scan 18 21 100 0=true)
  obtain ⟨g,t,_⟩ := scanSound (by decide : 58<100) (by decide : 1000≤1000)
    (by decide +kernel : scan 27 58 1000 0=true)
  exact ⟨⟨f,h⟩,⟨g,t⟩⟩

/-- If a deficit stays nonnegative, its upper bound must drop
    according to this list of strict post-boundary tests. -/
inductive PostSteps (K : Nat) : Nat → Nat → Nat → Prop
  | done {i v} (small : v<100) (drop : roof v+D.s i<K+1) : PostSteps K i v 1
  | step {i v w n} (small : v<100) (drop : roof v+D.s i≤K+1+w)
      (rest : PostSteps K (i+1) w n) : PostSteps K i v (n+1)

private theorem clear18 : PostSteps 18 0 21 3 := by
  refine .step (w:=10) (by decide) ?_ (.step (w:=0) (by decide) ?_ (.done (by decide) ?_))
  all_goals rw [digit (by decide)] <;> decide

private theorem clear27 : PostSteps 27 0 58 4 := by
  refine .step (w:=43) (by decide) ?_ (.step (w:=24) (by decide) ?_
    (.step (w:=4) (by decide) ?_ (.done (by decide) ?_)))
  all_goals rw [digit (by decide)] <;> decide

variable {C K c i x y j n m V N : Nat} {f : Nat → Nat}

/-- Complementation on the full word behind an aligned boundary. -/
theorem leftDigits (align : 10^m ∣ C) (pos : 0<C) (small : x<10^m) :
    D.s (C-1-x)+D.s x=D.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C=(q-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r<10^m) : D.s (C-1-r)+D.s r=D.s (q-1)+9*m := by
    have t : D.s (10^m-1-r)+D.s r=9*m := D.complement m r hr
    have f : D.s ((q-1)*10^m+(10^m-1-r))=D.s (q-1)+D.s (10^m-1-r) :=
      D.prefixSum (q-1) m _ (by change _<10^m;omega)
    rw [show C-1-r=(q-1)*10^m+(10^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

private theorem smallPost {t : Nat} (align : 10^m ∣ C) (pos : 0<C)
    (bd : D.s (C-1)+1=D.s C+K) (size : 100≤10^m) (hc : 2≤c)
    (g : PostSteps K t V n) (time : t+n≤100) (le : x≤V) :
    Return C c (t+n) (C+t) (C-1-x) := by
  have room := Nat.le_of_dvd pos align
  have above (r : Nat) (hr : r<100) : D.s (C+r)=D.s C+D.s r := by
    obtain ⟨q,eq⟩ := align
    rw [eq,Nat.mul_comm]
    have u : D.s (q*10^m+r)=D.s q+D.s r := D.prefixSum q m _ (by change r<10^m;omega)
    have v : D.s (q*10^m+0)=D.s q+D.s 0 := D.prefixSum q m _ (by change 0<10^m;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at v
    rw [u,v]
  induction g generalizing x with
  | @done t v small drop =>
    have := roofBound le small
    have := leftDigits align pos (x:=x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    refine ⟨C+t+1,z,by omega,by omega,by unfold z;omega,.step ?_ (.refl _ _)⟩
    unfold z;omega
  | @step t v w n small drop rest ih =>
    have low : w<100 := by cases rest <;> assumption
    have := roofBound le small
    have := leftDigits align pos (x:=x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    have eq : z+D.s (C+t)=C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤z
    · exact ⟨C+t+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨j,y,prog,lim,ok,path⟩ := ih (x:=C-1-z) (by omega) (by omega)
    rw [show C-1-(C-1-z)=z by omega] at path
    exact ⟨j,y,by omega,by omega,ok,.step eq path⟩

/-- Once the distance is below a boundary, use its decreasing
    clock until the next hit or invoke the post-boundary estimate. -/
theorem waitBelow (hc : 2≤c) (room : V<C) (fit : V<N)
    (left : ∀ r<N, D.s (C-1-r)+D.s r=D.s (C-1))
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
    let z := C-1-x+D.s (C-1-x)+c-D.s i
    have eq : z+D.s i=C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤z
    · exact ⟨i+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨k,y,prog,lim,ok,path⟩ := ih (i:=i+1) (x:=C-1-z) (by omega) (by omega) (by omega)
    rw [show C-1-(C-1-z)=z by omega] at path
    exact ⟨k,y,by omega,lim,ok,.step eq path⟩

theorem fall (hc : 2≤c) (room : V<C) (fit : V<N)
    (left : ∀ r<N, D.s (C-1-r)+D.s r=D.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r≤V, Return C c n C (C-1-r))
    (drop : D.s (C-1)+1=D.s C+K)
    (time : i+1+j=C) (small : j<N) (high : C≤x) (digitBound : D.s C≤D.s x) :
    Return C c n i x := by
  have e := left j small
  rw [show C-1-j=i by omega] at e
  have := cap.fall j small
  have := cap.bound j (by omega)
  let z := x+D.s x+c-D.s i
  have eq : z+D.s i=x+D.s x+c := by unfold z;omega
  by_cases ok : C≤z
  · exact ⟨i+1,z,by omega,by omega,ok,.step eq (.refl _ _)⟩
  obtain ⟨k,y,prog,lim,top,path⟩ := waitBelow hc room fit left cap post time
    (Nat.le_of_lt small) (x:=C-1-z) (by omega)
  rw [show C-1-(C-1-z)=z by omega] at path
  exact ⟨k,y,by omega,lim,top,.step eq path⟩

theorem smallFall (hc : 2≤c) (order : m=2 ∨ m=3)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1=D.s C+9*m)
    (time : i+1+j=C) (small : j<10^m) (high : C≤x) (digitBound : D.s C≤D.s x) :
    Return C c (if m=2 then 3 else 4) i x := by
  have pos : 0<C := by omega
  have sz := Nat.le_of_dvd pos align
  rcases order with rfl|rfl
  · obtain ⟨f,g⟩ := smallOrders.1
    change 100≤C at sz
    exact fall hc (by omega : 21<C) (by decide) (fun _ h => leftDigits align pos h)
      g (fun _ h => smallPost align pos drop (by decide) hc clear18 (by decide) h)
      drop time small high digitBound
  obtain ⟨f,g⟩ := smallOrders.2
  change 1000≤C at sz
  exact fall hc (by omega : 58<C) (by decide) (fun _ h => leftDigits align pos h)
    g (fun _ h => smallPost align pos drop (by decide) hc clear27 (by decide) h)
    drop time small high digitBound

end Classification.Decimal.Ascend

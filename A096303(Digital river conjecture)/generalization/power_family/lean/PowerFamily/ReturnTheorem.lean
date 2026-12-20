import PowerFamily.Carry
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem advanceCheckpoint {m d : Nat} (hd : d≤D)
    {v : Nat → Nat} {start : Nat} (hs : R.Follows v start) (t : Nat) (hl : start≤t)
    (al : R.EqD (v t) t) (ht : t≤v t) (hv : v t<d*b^m) :
    ∃ i, t<i ∧ i≤d*b^m ∧ i≤v i ∧ R.Safe v t i := by
  have hsafe : R.s t≤R.F (v t)+1 := by have := R.s_self t;unfold F;omega
  by_cases h : t+1≤v (t+1)
  · exact ⟨t+1,by omega,by omega,h,R.prepend hsafe (fun i l r => by omega)⟩
  have gt : t<v t := by
    have e := hs t hl
    by_cases he : v t=t
    · unfold F at e;rw [he] at e;omega
    omega
  have gap := al.step (by omega)
  have next := R.nextAligned hs hl al hsafe
  have lag := next.symm.step (by omega)
  obtain ⟨k,p,lo,hi,r,w,hp,hs'⟩ := R.separate m d _ _ hd gt hv
  let C := (p+1)*b^k
  let j := C-1-t
  have a := R.leftDigits lo hi
  change R.s t+R.s j=_ at a
  have e := hs t hl
  unfold F at e
  have size := R.low
  have hk : 3≤k := by
    by_cases l : k≤2
    · have := Nat.mul_le_mul_left D l;omega
    omega
  have g : R.Recovered v (t+1) (C+b^k) := by
    by_cases small : k=3
    · subst k
      have p' : t+1≤v (t+1)+D := by
        by_cases low : v (t+1)+D<t+1
        · have ex : R.EqD ((v (t+1):Int)+D) ((t+1:Nat):Int) := by
            obtain ⟨m,z⟩ := next
            exact ⟨m+1,by rw [Int.mul_add,Int.mul_one];omega⟩
          have := ex.symm.step (by omega)
          omega
        omega
      have close : v t ≤ t+D := by
        by_cases high : t+D<v t
        · have x : R.EqD (v t) ((t:Int)+D) := by
            obtain ⟨m,w⟩ := al
            exact ⟨m-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
          have := x.step (by omega)
          omega
        omega
      exact R.smallLoss hp (C:=C) rfl hs (by omega) (j:=j) (by unfold j C;omega)
        p' next (by unfold j C;omega)
    exact R.largeLoss (by omega : 4≤k) hp (C:=C) rfl hs (by omega : start≤t+1)
      (j:=j) (by unfold j C;omega) (by unfold C;omega) next
  obtain ⟨i,l,u,q,s⟩ := g
  unfold C at u
  exact ⟨i,l,by omega,q,R.prepend hsafe s⟩

theorem alignedReturn {m d : Nat} (hd : d≤D)
    {v : Nat → Nat} {start : Nat} (hs : R.Follows v start) (t : Nat) (hl : start≤t)
    (al : R.EqD (v t) t) (ht : t≤v t) (hb : t≤d*b^m) :
    ∃ i, t≤i ∧ i≤d*b^m ∧ d*b^m≤v i ∧ R.Safe v t i := by
  generalize eq : d*b^m-t=fuel
  induction fuel using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
  by_cases h : d*b^m≤v t
  · exact ⟨t,by omega,hb,h,fun i l r => by omega⟩
  obtain ⟨i,l,r,u,w⟩ := R.advanceCheckpoint hd hs t hl al ht (by omega : v t<d*b^m)
  obtain ⟨j,a,g,c,p⟩ := ih (d*b^m-i) (by omega) i (by omega) (R.along hs hl al (by omega) w) u r rfl
  refine ⟨j,by omega,g,c,?_⟩
  intro z hz hz'
  by_cases he : z<i
  · exact w z hz he
  exact p z (by omega) hz'


theorem returnTheorem {m d : Nat} (hd : d≤D)
    {v : Nat → Nat} (t : Nat) (hs : R.Follows v t)
    (ready : t≤4 ∨ R.EqD (v t) t) (ht : t≤v t) (hb : t≤d*b^m) :
    ∃ i, t≤i ∧ i≤d*b^m ∧ d*b^m≤v i ∧ R.Safe v t i := by
  rcases ready with l|a
  · have exp := R.exponentBound
    have digit := R.base
    have smallRun (n : Nat) (hn : n≤R.a) : t+n≤v (t+n) ∧ R.Safe v t (t+n) := by
      induction n with
      | zero => exact ⟨ht,fun i h h' => by omega⟩
      | succ n ih =>
        obtain ⟨p,s⟩ := ih (by omega)
        have u := R.small (t+n) (by omega)
        have q : 2*(t+n)≤R.F (v (t+n)) := by
          unfold F
          by_cases h : v (t+n)<b
          · rw [R.small _ h];omega
          omega
        rw [← Nat.add_assoc]
        have a := hs (t+n) (by omega)
        refine ⟨by omega,?_⟩
        intro i hi hj
        by_cases h : i=t+n
        · subst i;omega
        exact s _ hi (by omega)
    by_cases early : d*b^m<t+R.a
    · obtain ⟨p,s⟩ := smallRun (d*b^m-t) (by omega)
      rw [Nat.add_sub_of_le hb] at p s
      exact ⟨_,hb,Nat.le_refl _,p,s⟩
    obtain ⟨p,s⟩ := smallRun R.a (by omega)
    let z := fun i => (v (t+i):Int)-((t+i:Nat):Int)
    have a : R.EqD (v (t+R.a)) (t+R.a:Nat) := by
      have turn (j : Nat) (hj : j<R.a) : R.EqD (z (j+1)) (2*z j) := by
        have e := hs (t+j) (by omega)
        have safe := s (t+j) (by omega) (by omega)
        obtain ⟨m,q⟩ := R.sDiff (v (t+j))
        obtain ⟨n,r⟩ := R.sDiff (t+j)
        unfold z F at *
        rw [← Nat.add_assoc]
        exact ⟨m-n,by rw [Int.mul_sub (D:Int) m n];omega⟩
      obtain ⟨m,h⟩ := R.erase z turn
      exact ⟨m,by unfold z at h;omega⟩
    obtain ⟨i,u,j,g,q⟩ := R.alignedReturn hd hs _ (by omega) a p (by omega : t+R.a≤d*b^m)
    refine ⟨i,by omega,j,g,?_⟩
    intro n h h'
    by_cases l : n<t+R.a
    · exact s _ h l
    exact q _ (by omega) h'
  exact R.alignedReturn hd hs t (by omega) a ht hb

end PowerFamily.Radix

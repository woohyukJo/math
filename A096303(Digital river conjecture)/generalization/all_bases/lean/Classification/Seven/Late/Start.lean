import Classification.Seven.Late.Defs
import Classification.Seven.After

namespace Classification.Seven.Late

variable {m e i x : Nat}

private def signedTag (i : Nat) (w : Int) :=
  ((i:Int)-1-w)%6=2 ∨ ((i:Int)-1-w)%6=4

private theorem tagStep {n : Nat} {w : Int} (g : signedTag i w) :
    signedTag (i+1) (step n e i w) := by
  unfold signedTag at *
  rw [step]
  split
  · have := residue w.toNat
    have := residue i
    omega
  have := residue (-1-w).toNat
  have := residue (i+e)
  omega

theorem tagEnd {n e i j x y : Nat} (tag : Tagged 2 0 i x) (p : Run n e i x j y) :
    Tagged 2 0 j y := by
  have preserve {a b : Nat} {v w : Int} (q : Run n e a v b w)
      (start : signedTag a v) : signedTag b w := by
    induction q with
    | refl => exact start
    | next _ _ ih => exact ih (tagStep start)
  unfold Tagged phase at *
  have last := preserve p (by unfold signedTag;omega)
  unfold signedTag at last
  omega

private theorem tiny {r : Nat} (hr : r≤33) : R.s r≤10 := by
  have e : R.s r=R.s (r/7)+r%7 := R.s_div _
  rw [e,R.small (r/7) (by change r/7<7;omega)]
  omega

/-- A common reverse bound before clock 7^m. At small orders a
    constant deficit bound suffices. -/
private theorem caps (hm : 1≤m) : ∃ f : Nat → Nat,
    (∀ t, f t<7^(m+2)) ∧
    (∀ t, 6*m≤f t+3+R.s t) ∧
    (∀ t r, r≤f (t+1) → r+R.s r≤f t+13+R.s t) ∧
    (m≤6 → f 0≤6*m-3) ∧ (6<m → f 0≤cap m) := by
  by_cases short : m≤6
  · have big : 7^3≤7^(m+2) := R.pow_mono (by omega : 3≤m+2)
    refine ⟨fun _ => 6*m-3,?_,?_,?_,?_,?_⟩
    all_goals dsimp only
    · intro;omega
    · intro;omega
    · intro t r hr
      have := tiny (by omega : r≤33)
      omega
    · intro;omega
    intro;omega
  obtain ⟨f,g⟩ := Seven.control (by omega : 2≤m)
  have size := Seven.size (by omega : 2≤m)
  have big : 7^m≤7^(m+2) := R.pow_mono (by omega : m≤m+2)
  refine ⟨f,fun t => by have := g.bound t;omega,g.fall,?_,by intro;omega,fun _ => g.bound 0⟩
  intro t r hr
  have := g.stay t r hr
  omega

private theorem reachPower (hm : 1≤m) (time : i≤7^m) (x : Nat) :
    ∃ w : Int, Run (m+2) e i x (7^m) w ∧
      (m≤6 → -1-w≤((6*m-3:Nat):Int)) ∧ (6<m → -1-w≤(cap m:Int)) := by
  obtain ⟨f,room,fall,stay,low,high⟩ := caps hm
  suffices go : ∀ n t (v : Int), t+n=7^m → -1-v≤(f n:Int) →
      ∃ w : Int, Run (m+2) e t v (7^m) w ∧ -1-w≤(f 0:Int) by
    obtain ⟨w,p,b⟩ := go (7^m-i) i x (by omega) (by omega)
    exact ⟨w,p,fun h => by have := low h;omega,fun h => by have := high h;omega⟩
  intro n
  induction n with
  | zero =>
    intro t v eq b
    rw [Nat.add_zero] at eq
    rw [eq]
    exact ⟨v,.refl _ _,b⟩
  | succ n ih =>
    intro t v eq b
    have clock : R.s (7^m-1-t)+R.s t=6*m := R.complement m t (by change t<7^m;omega)
    rw [show 7^m-1-t=n by omega] at clock
    have next : -1-step (m+2) e t v≤(f n:Int) := by
      rw [step]
      split
      · have := fall n;omega
      have := R.addSmall t e
      have := stay n (-1-v).toNat (by omega)
      omega
    obtain ⟨w,p,bnd⟩ := ih (t+1) _ (by omega) next
    exact ⟨w,.next (by have := room (n+1);omega) p,bnd⟩

private theorem recoverLarge {w : Int} (hm : 6<m) (he : e≤1)
    (low : -1-w≤(cap m:Int)) :
    ∃ j y : Nat, j≤10 ∧ Run (m+2) e (7^m) w (7^m+j) y := by
  obtain ⟨S,digits,budget⟩ := Seven.budget (by omega : 6≤m)
  have size := Seven.size (by omega : 2≤m)
  have wide : 7^m≤7^(m+2) := R.pow_mono (by omega : m≤m+2)
  let gain := 6*m-S-6
  suffices go : ∀ n t (v : Int), t+n=10 → -1-v≤(cap m:Int) → -v≤((n*gain:Nat):Int) →
      ∃ j y : Nat, j≤10 ∧ Run (m+2) e (7^m+t) v (7^m+j) y from
    go 10 0 w rfl low (by unfold gain;omega)
  intro n
  induction n with
  | zero =>
    intro t v eq _ lim
    rw [Nat.zero_mul] at lim
    refine ⟨t,v.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0≤v)]
    exact .refl _ _
  | succ n ih =>
    intro t v eq bound lim
    by_cases pos : 0≤v
    · refine ⟨t,v.toNat,by omega,?_⟩
      rw [Int.toNat_of_nonneg pos]
      exact .refl _ _
    have cost : R.s (t+e)≤6 := by
      have limit : t+e≤10 := by omega
      rw [digEq _ (by omega)]
      unfold dig;omega
    have := R.subadd (7^m) (t+e)
    rw [← Nat.add_assoc,show R.s (7^m)=1 from R.powSum _] at this
    have := digits (-1-v).toNat (by omega)
    have rise : v+gain≤step (m+2) e (7^m+t) v := by
      rw [step,if_neg pos]
      unfold gain;omega
    rw [Nat.succ_mul] at lim
    obtain ⟨j,y,b,p⟩ := ih (t+1) (step (m+2) e (7^m+t) v) (by omega) (by omega) (by omega)
    exact ⟨j,y,b,.next (by omega) p⟩

theorem start {m e i x : Nat} (hm : 1≤m) (he : e≤1) (time : i≤7^m)
    (tag : Tagged 2 0 i x) :
    ∃ j y : Nat, j≤10 ∧ (m≤6 → j≤1) ∧ Tagged 2 0 (7^m+j) y ∧
      Run (m+2) e i x (7^m+j) y := by
  obtain ⟨w,p,short,long⟩ := reachPower (e:=e) hm time x
  by_cases pos : 0≤w
  · have q : Run (m+2) e i x (7^m+0) w.toNat := by rw [Int.toNat_of_nonneg pos];exact p
    exact ⟨0,w.toNat,by decide,by intro;decide,tagEnd tag q,q⟩
  by_cases sm : m≤6
  · have bound := short sm
    have small := tiny (by omega : (-1-w).toNat≤33)
    have room : 7^3≤7^(m+2) := R.pow_mono (by omega : 3≤m+2)
    have cost := R.addSmall (7^m) e
    rw [show R.s (7^m)=1 from R.powSum _] at cost
    let z := step (m+2) e (7^m) w
    have nonneg : 0≤z := by unfold z;rw [step,if_neg pos];omega
    have q : Run (m+2) e i x (7^m+1) z.toNat := by
      rw [Int.toNat_of_nonneg nonneg]
      exact p.trans (.next (by omega) (.refl _ _))
    exact ⟨1,z.toNat,by decide,by intro;decide,tagEnd tag q,q⟩
  obtain ⟨j,y,b,r⟩ := recoverLarge (by omega) he (long (by omega))
  exact ⟨j,y,b,by intro;omega,tagEnd tag (p.trans r),p.trans r⟩

end Classification.Seven.Late

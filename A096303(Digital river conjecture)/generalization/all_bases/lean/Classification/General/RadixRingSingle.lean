import Classification.General.RadixRingPeriod

/-! A unique low representative is impossible. Moving backward, the state must increase at every visit to that representative, yet can never exceed it. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem Move.monotone (low : 2*L<b-1) (step : Move b d z w)
    (cap : 2*d<b-1 → d≤L) (le : z≤L) : z≤w ∧ w≤L ∧ (d=L → z<w) := by
  unfold Move at step
  by_cases h : 2*d<b-1
  · have := cap h;omega
  omega

theorem Walk.rise (path : Walk c i f N V) (low : 2*L<b-1)
    (cap : ∀ y, Low c y → y≤L) (l : V 0≤L) (right : j≤N) :
    V j≤L ∧ ∀ k≤j, V k≤V j := by
  induction j with
  | zero => exact ⟨l,by intro k h;rw [show k=0 by omega];omega⟩
  | succ j ih =>
    obtain ⟨small,old⟩ := ih (by omega)
    have new := (path.step j right).monotone low
      (fun h => cap _ ⟨⟨_,rfl⟩,h⟩) small
    refine ⟨new.2.1,?_⟩
    intro k hk
    by_cases eq : k=j+1
    · subst k;exact Nat.le_refl _
    exact Nat.le_trans (old k (by omega)) new.1

theorem Walk.repeated (path : Walk c i f N V) (low : 2*L<b-1)
    (cap : ∀ y, Low c y → y≤L) (l : V 0≤L)
    (pos : 1≤s) (fit : s≤c.len) (atFirst : c.back i s=L)
    (time : k*c.len≤N) : V 0+k≤V (k*c.len) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at time ⊢
    have prev := ih (by omega)
    let j := k*c.len+s-1
    have eq : j+1=s+k*c.len := by unfold j;omega
    have before := path.rise low cap l (j:=j) (by omega)
    have step := (path.step j (by omega)).monotone low
      (fun h => cap _ ⟨⟨_,rfl⟩,h⟩) before.1
    have old := before.2 (k*c.len) (by unfold j;omega)
    have up := step.2.2 (by rw [eq,c.prev_period,atFirst])
    have after := (path.rise low cap l time).2 (j+1) (by omega)
    omega

theorem Prices.not_single (a : Prices c L G) (arc : Arc c x x d) : False := by
  have lx : L=x := arc.full _ a.low
  subst x
  have cost := arc.budget a.base
  obtain ⟨i,g,rfl,eq⟩ := arc
  have len := (g.full eq).1
  have large := c.width.1
  let j := i+(d-1)
  have above : b-1<2*c.atIndex j := g.high _ (by omega) (by omega)
  have same : c.atIndex (j+1)=c.atIndex i := by
    rwa [show j+1=i+d by unfold j;omega]
  have low := g.left
  have high : 4<c.atIndex i := by
    have := c.step i
    have := g.high 1 (Nat.le_refl _) (by omega)
    have := a.base;omega
  obtain ⟨f,V,min,max,path⟩ := a.path j
  have next := c.step j
  have upper := a.top j
  have l := a.assigned g.left
  have start := a.drift i (d-1)
  change G i≤G j+(d-1) at start
  have small := path.wrap (by have := a.base;omega)
  have lower := path.low
  have le : V 0≤c.atIndex i := by omega
  have init : c.back j (d-1)=c.atIndex i := by
    unfold j
    rw [c.reverseAt (Nat.le_refl _),Nat.sub_self,Nat.add_zero]
  have time : (d+1)*c.len≤cutoff b := by rwa [len]
  have result := path.repeated low (fun _ h => a.max h) le (by omega : 1≤d-1) (by omega) init time
  have bound := path.rise low (fun _ h => a.max h) le time
  omega

end Classification.General.Radix

import Classification.General.WordFull

/-!
Absolute signed heights. Each local step uses a block origin U
divisible by M = b^4 and the two deficits relative to U+M-1.
The output is allowed to decrease along the same residue class
when the next comparison begins.
-/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {t l h m s U V limit start goal : Nat} {X Y Z x y : Int}

def height (b U v : Nat) : Int := (U:Int) + ↑(b^4 : Nat) - 1 - v

def Edge (J : Job) (t : Nat) (X Y : Int) : Prop :=
  ∃ U i v w : Nat, J.b^4 ∣ U ∧ U+i=t ∧ X=height J.b U v ∧ Y=height J.b U w ∧
    Step J i v w ∧ J.clearance ≤ w+1 ∧ J.b^4 ≤ (i+1)+J.allowance+w+1

/-- The first height may be adjusted immediately, the last one is
prescribed exactly. -/
def Route (J : Job) (l h : Nat) (X Y : Int) :=
  l ≤ h ∧ ∃ f : Nat → Int, f l ≤ X ∧ (↑(J.b-1 : Nat) : Int) ∣ X-f l ∧
    f h=Y ∧ ∀ t, l ≤ t → t < h → Edge J t (f t) (f (t+1))

theorem Edge.lower (h : Edge J t X Y) (le : Z ≤ Y)
    (eq : (↑(J.b-1 : Nat) : Int) ∣ Y-Z) : Edge J t X Z := by
  obtain ⟨U,i,v,w,div,time,start,last,step,cap,lead⟩ := h
  let u := w+(Y-Z).toNat
  have ge : w ≤ u := Nat.le_add_right _ _
  have same : u%(J.b-1) = w%(J.b-1) := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,
       show (u:Int)-w = Y-Z by unfold u; omega]
    exact Int.emod_eq_zero_of_dvd eq
  refine ⟨U,i,v,u,div,time,start,?_,step.weaken ge same,by omega,by omega⟩
  unfold height at *
  unfold u
  omega

theorem Route.append (p : Route J l m X Y) (q : Route J m h Y Z) :
    Route J l h X Z := by
  obtain ⟨order,f,init,mod,last,step⟩ := p
  obtain ⟨order',f',init',mod',last',step'⟩ := q
  subst Y
  let g (t : Nat) := if t < m then f t else f' t
  have enter : g l ≤ X ∧ (↑(J.b-1 : Nat) : Int) ∣ X-g l := by
    unfold g
    split
    · exact ⟨init,mod⟩
    have e : l=m := by omega
    subst l
    exact ⟨by omega,by
      rw [show X-f' m=X-f m+(f m-f' m) by omega]
      exact Int.dvd_add mod mod'⟩
  refine ⟨by omega,g,enter.1,enter.2,by unfold g; rwa [if_neg (by omega : ¬h<m)],?_⟩
  intro t low top
  unfold g
  by_cases early : t < m
  · rw [if_pos early]
    have here := step t low early
    split
    · exact here
    rw [show m=t+1 by omega] at init' mod'
    exact here.lower init' mod'
  rw [if_neg early,if_neg (by omega : ¬t+1<m)]
  exact step' t (by omega) top

theorem Chain.route (p : Chain J limit 0 h start goal)
    (div : J.b^4 ∣ U) (cap : J.clearance ≤ goal+1) (lead : J.b^4 ≤ h+J.allowance+goal+1) :
    Route J U (U+h) (height J.b U start) (height J.b U goal) := by
  obtain ⟨_,v,init,same,last,step⟩ := p
  let f (t : Nat) := height J.b U (v (t-U))
  have enter : f U = height J.b U (v 0) := by simp [f]
  have eq : (↑(J.b-1 : Nat) : Int) ∣ height J.b U start - f U := by
    rw [enter,show height J.b U start - height J.b U (v 0) = (v 0:Int)-start by
      unfold height; omega]
    exact residue same
  refine ⟨by omega,f,?_,eq,?_,?_⟩
  · rw [enter]; unfold height; omega
  · simp only [f,Nat.add_sub_cancel_left,last]
  intro t low top
  let j := t-U
  have before : j < h := by unfold j; omega
  have endpt : J.clearance ≤ v (j+1)+1 ∧ J.b^4 ≤ (j+1)+J.allowance+v (j+1)+1 := by
    by_cases endAt : j+1=h
    · rw [endAt,last]
      exact ⟨cap,lead⟩
    have next := (step (j+1) (Nat.zero_le _) (by omega)).2
    exact ⟨next.cap,next.lead⟩
  exact ⟨U,j,v j,v (j+1),div,Nat.add_sub_of_le low,rfl,
    by unfold f; rw [show t+1-U=j+1 by unfold j; omega],
    (step j (Nat.zero_le _) before).2,endpt.1,endpt.2⟩

end Classification.General.LowerWord

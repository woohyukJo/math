import Classification.General.RadixFinalHold

/-! A unit-width exclusion at the common price gives a finite capture window in block zero, even for unbounded group counts. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

open Classification.General.Launch Physical
variable {I : Nat}

variable {t' u' : Nat}

open Projection

def ListDelay (c : Orbit b) (plan : Plan) (A : Int) (h : Nat) :=
  ∀ i<c.groups, SiteTiming.Delay b A (c.Group i) 1 (A+2-plan.floor i).toNat h (h^3+1)

theorem ListDelay.early (delay : ListDelay c plan A (r+1)) (large : 3≤r)
    (fit : i<c.groups) : Matched.Early b r A (plan.floor i) (c.Group i) := by
  have room : square (r+2)≤(r+1)^3 := by
    calc
      _ ≤ 2*(r+1)*(2*(r+1)) :=
        Nat.mul_le_mul (by omega : r+2≤2*(r+1)) (by omega)
      _ = 4*((r+1)*(r+1)) := by rw [Nat.mul_mul_mul_comm]
      _ ≤ (r+1)^3 := by
        rw [Nat.pow_succ' (n:=2),Nat.pow_two]
        exact Nat.mul_le_mul_right _ (by omega)
  intro lo hi f τ w p hit small ok phase
  have := delay i fit hit (by omega) ok phase
  rw [Nat.add_sub_cancel] at this;omega

theorem cells (peaks : plan.Peaks c) (delay : ∀ h≥N, ListDelay c plan A h) :
    ∃ n, ∀ h≥n, CellEstimate b A square (RowClass c.asRow A) h := by
  have individual (i : Fin c.groups) :
      ∃ n, ∀ h≥n, CellEstimate b A square (Phases b A (c.Group i.val)) h := by
    obtain ⟨_,_,peak⟩ := peaks i.val i.isLt
    have := c.base
    exact eventual_estimate (N:=N+c.len+3) (by omega) peak
      (fun r hr => (delay (r+1) (by omega)).early (by omega) i.isLt)
      (fun r hr => c.rotates _ (by omega))
  obtain ⟨n,fit⟩ := fin_bound (fun i => Classical.choose (individual i))
  refine ⟨n,?_⟩
  intro h hh
  have all (i : Fin c.groups) : CellEstimate b A square (Phases b A (c.Group i.val)) h :=
    Classical.choose_spec (individual i) h (Nat.le_trans (fit i) hh)
  have select {lo hi : Nat} {f : Nat → Nat} (ok : RowClass c.asRow A lo hi f) :
      ∃ i : Fin c.groups, Phases b A (c.Group i.val) lo hi f := by
    obtain ⟨p,⟨k,_,hp⟩,phase⟩ := ok
    exact ⟨⟨k%c.groups,Nat.mod_lt _ c.positive⟩,p,⟨k,rfl,hp⟩,phase⟩
  constructor
  · intro lo hi f τ w hit start ok
    obtain ⟨i,phase⟩ := select ok
    exact (all i).late hit start phase
  intro lo hi f τ w hit start ok before
  obtain ⟨i,phase⟩ := select ok
  exact (all i).inherited hit start phase before

def Capture (c : Orbit b) (A : Int) (h T W : Nat) :=
  ∀ {e d0 Y x k : Nat}, BridgeBoundary b e d0 h Y A →
    (2^k*c.seed+(x+e))%(b-1)=0 → FreshMark b e h Y x A → EarlyHit b e (b^h) Y T W x

theorem capture (hb : 11≤b) (low : A≤↑((b+2)/3:Nat))
    (peaks : plan.Peaks c) (delay : ∀ h≥N, ListDelay c plan A h) :
    ∃ n T W, ∀ h≥n, Capture c A h T W := by
  obtain ⟨H,est⟩ := cells peaks delay
  have pos (h : Nat) (large : H+2≤h) : PositiveAt b A square (RowClass c.asRow A) h := by
    apply positive_at (by omega) low (by omega)
    rintro _ ⟨k,_,rfl⟩
    exact c.stable_group (i:=k%c.groups) ⟨k,rfl,rfl⟩
  have closed (h : Nat) (_ : H+2≤h) : Closed b h (square h) (RowClass c.asRow A) :=
    closed_phases (all_rotate c.asRow 1 _ (Nat.one_dvd _))
  obtain ⟨n,T,W,win⟩ := square_window (by omega) (fun h hh => est h (by omega)) closed pos
  obtain ⟨m,fit⟩ := square_room (by omega : 2≤b) (A.natAbs : Int)
  refine ⟨n+m,T,W,?_⟩
  intro h hh e d0 Y x k edge phase fresh
  obtain ⟨_,_,_,E,mark,ok⟩ := fresh
  have room := (fit h (by omega)).1
  rw [Nat.mul_succ,Int.toNat_ofNat] at room
  exact E.early_of_mark (r:=c.asRow) edge c.base phase mark
    (by omega : (b-1)*h+A.natAbs≤square h) ok win (by omega)

end Classification.General.Radix

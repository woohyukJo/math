import Classification.General.Concentration
import Classification.General.TimingPortion

/-!
Pass from any increase of a running record to a cell crossing. All
fixed-resolution caps required for diagonal extraction hold for genuine
first hits, including varying entry and stop clocks.
-/
namespace Classification.General

open CoarseExtremal CellPrice Mass ExtremalCell

variable {b M i h level a P Q D V : Nat} {A : Int} {z : Weight}
  {H : Nat → Nat} {y : Nat → Nat → Nat}

/-- A witness is needed only on cells with actual increase. -/
def Realized (b : Nat) (A : Int) (H : Nat → Nat) (y : Nat → Nat → Nat) : Prop :=
  ∀ n i h, i*b^h+b^h ≤ b^(H n) → y n (i*b^h) < y n (i*b^h+b^h) →
    Crosses b i h (H n) (y n (i*b^h)) (y n (i*b^h+b^h)) A

theorem PortionHit.crosses {H lo hi τ w : Nat} {x : Nat → Nat}
    (hit : PortionHit b A (b^H) lo hi x τ w)
    (rise : portionRecord (b^H) lo hi x (i*b^h) <
      portionRecord (b^H) lo hi x (i*b^h+b^h)) :
    Crosses b i h H (portionRecord (b^H) lo hi x (i*b^h))
      (portionRecord (b^H) lo hi x (i*b^h+b^h)) A := by
  obtain ⟨l,r,start,lt,last,_,_,low,high,seg,below⟩ := hit.record_segment rise
  refine ⟨l,r,x,⟨by omega,start,by rw [Nat.succ_mul]; exact last,below,?_⟩,low,high⟩
  intro t hlo hhi
  rw [seg t hlo hhi,Chart.positive]
  omega

def hitRecords (b : Nat) (H lo hi : Nat → Nat) (x : Nat → Nat → Nat) :=
  fun n => portionRecord (b^(H n)) (lo n) (hi n) (x n)

theorem actual_records (hb : 2 ≤ b) {lo hi τ w : Nat → Nat} {x : Nat → Nat → Nat}
    (deep : ∀ D, ∃ N, ∀ n ≥ N, D ≤ H n)
    (hits : ∀ n, PortionHit b A (b^(H n)) (lo n) (hi n) (x n) (τ n) (w n)) :
    Records b H (hitRecords b H lo hi x) ∧ Realized b A H (hitRecords b H lo hi x) :=
  ⟨⟨hb,deep,fun n i _ => (hits n).record_bound i,fun n _ _ ij _ => (hits n).record_mono ij⟩,
    fun n _ _ _ rise => (hits n).crosses rise⟩

theorem Realized.caps (move : Realized b A H y) (hb : 3 ≤ b) (hz : z.Valid)
    (R : Records b H y) : ∃ M, LevelCaps (R.grids hz) M := by
  obtain ⟨M,bound⟩ := capped hb hz A
  refine ⟨M,?_⟩
  intro res
  obtain ⟨h₀,cap⟩ := bound res
  obtain ⟨n₀,deep⟩ := R.deep (res+h₀)
  refine ⟨n₀,?_⟩
  intro n hn s cell
  let h := H n-res
  have he : res+h = H n := by have := deep n hn; unfold h; omega
  have hhigh : h₀ ≤ h := by have := deep n hn; omega
  obtain ⟨i,left⟩ := cell.aligned
  change s = b^h*i at left
  rw [Nat.mul_comm] at left
  subst s
  have top : i*b^h+b^h ≤ b^(H n) := cell.last
  have c := cap h hhigh i (y n (i*b^h)) (y n (i*b^h+b^h))
  rw [he] at c
  by_cases lt : y n (i*b^h) < y n (i*b^h+b^h)
  · exact c top lt (R.bounded n _ top) (move n i h top lt)
  have le := R.monotone n _ _ (Nat.le_add_right _ _) top
  have eq : y n (i*b^h) = y n (i*b^h+b^h) := by omega
  change cumulative z b (H n) (y n (i*b^h+b^h)) - cumulative z b (H n) (y n (i*b^h)) ≤ _
  rw [eq,Nat.sub_self]
  exact Nat.zero_le _

end Classification.General

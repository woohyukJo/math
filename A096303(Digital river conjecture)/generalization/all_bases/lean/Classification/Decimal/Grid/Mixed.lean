import Classification.Decimal.Grid.Move
import Classification.Decimal.Grid.Slide
import Classification.Decimal.Grid.SlideTest

namespace Classification.Decimal.Grid
open Envelope

variable {c k X T Y U i x : Nat}

/-- A complete word of the comparison with coefficient c. -/
def UnitWord (c k : Nat) := Bound c 0 (10^(8+k)) (pad k c)
  (10^(8+k)+pad k c) (10^(8+k)+pad k c)

theorem slide (hk : 84≤k) (hc : 4≤c ∧ c≤5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : valid X T Y U=true) (low : UnitWord (c-1) (k-4)) :
    At c k i x Y U := by
  obtain ⟨lt,lim,stop,cost⟩ := validSound g
  let n := Y-X-1
  have dif : Y-X=n+1 := by unfold n;omega
  have add : Y=X+(n+1) := by omega
  have eq : space k Y=space k X+space k (n+1) := by rw [add,space,Nat.add_mul];rfl
  have clock (v : Nat) : time k (10*v)=space k v := by
    rw [time,space,Nat.mul_comm 10 v,Nat.mul_assoc,← Nat.pow_succ']
  have beginAt : space k (T/10)≤time k T := by
    rw [← clock];exact Nat.mul_le_mul_right _ (by omega : 10*(T/10)≤T)
  have endAt : time k U=space k (T/10)+(n+1)*10^(k+4) := by
    rw [stop,dif,clock,space,Nat.add_mul];rfl
  unfold UnitWord at low
  have size : pad (k-4) (c-1)=pad k c := by unfold pad;congr 1;omega
  rw [size,show 8+(k-4)=k+4 by omega] at low
  have p := slideBlock hk hc (by omega : X+(n+1)≤10000)
    (V:=T/10) (fun t b => cost t (by omega)) low
  have sx := start.1
  refine ⟨by rw [eq];omega,?_⟩
  intro j y r hi
  rw [endAt] at hi
  rw [eq,Nat.add_assoc]
  by_cases early : j≤time k T
  · have := start.2 r early;omega
  by_cases late : space k (T/10)≤i
  · exact (p late hi sx tag r).1
  obtain ⟨z,b,a⟩ := r.cutAt (by omega : i≤space k (T/10)) (by omega)
  exact (p (Nat.le_refl _) hi (start.2 b beginAt) (b.tagged tag) a).1

def test (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X==F && T==G
  | X,T,F,G,(Y,U,Z)::rows =>
    (if Z=0 then valid X T Y U else massTest c X T Y U Z) && test c Y U F G rows

theorem walk {F G : Nat} {rows : Rows} (hk : 84≤k) (hc : 4≤c ∧ c≤5)
    (tag : Tagged c 0 i x) (start : At c k i x X T) (low : UnitWord (c-1) (k-4))
    (ok : test c X T F G rows=true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    rw [← ok.1,← ok.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [test,Bool.and_eq_true] at ok
    obtain ⟨edge,tail⟩ := ok
    apply ih _ tail
    split at edge
    · exact slide hk hc tag start edge low
    exact move (by omega) (by omega) tag start (checked edge)

theorem unitOfRoute (g : ∀ i x, x≤pad k c → Tagged c 0 i x → At c k i x 10000 100000) :
    UnitWord c k := by
  intro i j x y time' small tag path
  have endAt : time k 100000=10^(8+k) := by
    change 10^5*10^(k+3)=_
    rw [← Nat.pow_add,show 5+(k+3)=8+k by omega]
  have level : space k 10000=10^(8+k) := by
    change 10^4*10^(k+4)=_
    rw [← Nat.pow_add,show 4+(k+4)=8+k by omega]
  have b := (g i x small tag).2 path (by rwa [endAt])
  rw [level] at b
  exact ⟨b,fun _ => b⟩

end Classification.Decimal.Grid

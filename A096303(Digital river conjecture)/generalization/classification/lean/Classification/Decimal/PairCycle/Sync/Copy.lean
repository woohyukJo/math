import Classification.Decimal.PairCycle.Sync.Data

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase U tick finish)

def offset (k T : Nat) := if T=10^k then 10^(k-1) else 9*10^(k-2)

variable {k T K e : Nat} {y : Nat → Int}

/-- The two origins have equal digit sums. Borrowing below the position
    origin exposes exactly k nines and decreases the prefix by one. -/
private theorem origins (g : Data k T K e) :
    10^k ∣ T ∧ 10^(k-2) ∣ offset k T ∧ D.s (offset k T)=D.s T ∧
    D.s (T-1)+1=D.s T+9*k ∧ offset k T+10^(k-2)≤10^k := by
  have hk := g.big
  have a : 10^(k-1)=10*10^(k-2) := by rw [← Nat.pow_succ',show (k-2).succ=k-1 by omega]
  have b : 10^k=10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]
  have pos : 0<10^k := D.pow_pos _
  unfold offset
  split
  next eq =>
    subst T
    have z : D.s (10^k-1-0)+D.s 0=9*k := D.complement k 0 pos
    rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at z
    rw [show D.s (10^k)=1 from D.powSum _,show D.s (10^(k-1))=1 from D.powSum _]
    exact ⟨Nat.dvd_refl _,Nat.pow_dvd_pow _ (by omega),rfl,by omega,by omega⟩
  next ne =>
    have eq : T=9*10^k := by have := g.kind;omega
    rw [eq,Speed.nineSum,Speed.nineSum,Speed.beforeNine]
    exact ⟨Nat.dvd_mul_left _ _,Nat.dvd_mul_left _ _,rfl,by omega,by omega⟩

private theorem widthBound (g : Data k T K e) : U (9*k-1)≤10^(k-2) :=
  D.pow_mono (by have := g.big;omega : (9*k-1)/18≤k-2)

theorem offsetTime (g : Data k T K e) : offset k T+U (9*k-1)≤10^k := by
  have := (origins g).2.2.2.2
  have := widthBound g
  omega

private theorem copyPhase {t : Nat} {w : Int} (g : Data k T K e)
    (phase : Phase (offset k T+t) w) : Phase t (w-(T:Int)) := by
  obtain ⟨_,div,eq,_,_⟩ := origins g
  have even : 2 ∣ offset k T :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by have := g.big;omega)) div)
  have modEq : offset k T%9=T%9 := by rw [residue,eq,← residue]
  unfold Phase at *
  split at phase <;> split <;> omega

private theorem copyTick {t : Nat} {w : Int} (g : Data k T K e)
    (time : t<U (9*k-1))
    (near : -((10^k:Nat):Int)<w-(T:Int) ∧ w-(T:Int)<((10^k:Nat):Int)) :
    tick K e (offset k T+(t+1)) w-(T:Int)=tick (9*k-1) 0 (t+1) (w-(T:Int)) := by
  obtain ⟨db,dc,eq,drop,_⟩ := origins g
  have ht := g.range.1
  have hk := g.big
  have cost := Speed.prefixDigits dc (Nat.lt_of_lt_of_le time (widthBound g))
  rw [eq] at cost
  rw [tick,if_pos (by omega : 0≤w),← Nat.add_assoc,Nat.add_sub_cancel,cost,tick,
    Nat.add_sub_cancel,Nat.add_zero t]
  split
  next pos =>
    have d := Speed.prefixDigits db (by omega : (w-(T:Int)).toNat<10^k)
    rw [show T+(w-(T:Int)).toNat=w.toNat by omega] at d
    omega
  next neg =>
    have pos : 0<10^k := D.pow_pos _
    have d := Ascend.leftDigits db (by omega) (by omega : (-1-(w-(T:Int))).toNat<10^k)
    rw [show T-1-(-1-(w-(T:Int))).toNat=w.toNat by omega] at d
    omega

private theorem finishAt (r : Ribbon k T K e y) {j : Nat} (time : j≤19*10^k) :
    finish K e (19*10^k) (y (19*10^k))=finish K e j (y j) := by
  suffices go : ∀ n, j≤n → n≤19*10^k → finish K e n (y n)=finish K e j (y j) from
    go _ time (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro lo _;rw [show j=0 by omega]
  | succ n ih =>
    intro lo hi
    by_cases same : j=n+1
    · rw [same]
    rw [finish,← r.step n hi]
    exact ih (by omega) (by omega)

theorem copy (r : Ribbon k T K e y)
    (near : ∀ t≤10^k, -((10^k:Nat):Int)<y t-(T:Int) ∧ y t-(T:Int)<((10^k:Nat):Int)) :
    ∃ z, Phase (U (9*k-1)) z ∧
      finish K e (19*10^k) (y (19*10^k))=
        finish K e (offset k T) ((T:Int)+finish (9*k-1) 0 (U (9*k-1)) z) ∧
      z=y (offset k T+U (9*k-1))-(T:Int) := by
  let A := offset k T
  let N := U (9*k-1)
  have cap : A+N≤10^k := offsetTime r.data
  have exactCopy : ∀ t≤N, finish (9*k-1) 0 t (y (A+t)-(T:Int))=y A-(T:Int) := by
    intro t
    induction t with
    | zero => intro _;rw [finish,Nat.add_zero]
    | succ t ih =>
      intro time
      have step : y (A+t)-(T:Int)=tick (9*k-1) 0 (t+1) (y (A+(t+1))-(T:Int)) := by
        rw [r.step (A+t) (by omega),Nat.add_assoc A t 1]
        exact copyTick r.data time (near _ (by omega))
      rw [finish,← step]
      exact ih (by omega)
  refine ⟨y (A+N)-(T:Int),copyPhase r.data (r.phase _ (by change A+N≤_;omega)),?_,rfl⟩
  rw [exactCopy N (Nat.le_refl _),show (T:Int)+(y A-(T:Int))=y A by omega]
  exact finishAt r (by change A≤_;omega)

end Classification.Decimal.PairCycle.Sync

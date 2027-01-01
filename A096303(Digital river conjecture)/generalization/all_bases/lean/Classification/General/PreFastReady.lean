import Classification.General.PreFastReverse

/-! A large ordinary input at clock one or two has an infinite
continuation. A uniform attachment threshold at clock one suffices
for the original clock-zero passage test. -/
namespace Classification.General.PreFast
open Matched WideTrack
open Physical.Pre (FastRecords)
open PreTerminal (Mark)

def Live (b g : Nat) (allow : Int → Prop) :=
  ∀ {p : Int} {lo v : Nat}, lo ≤ 2 → allow p → buffer b ≤ v →
    Chart.Normal b g ⟨lo,v⟩ p → ∃ x, x lo=v ∧ Path b g p lo x

def Ready (b g N : Nat) (P : Mark → Prop) (allow : Int → Prop) :=
  ∃ M, ∀ {p : Int} {x : Nat → Nat}, allow p → Path b g p 1 x →
    M ≤ x 1 → Attached b N P 1 x

variable {r : Obstruction.Row} {D : Requests.Data} {g i N L U : Nat} {P : Mark → Prop}

theorem live (tests : WideWitness.jobs.all WideWitness.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (price : D.C ≤ ↑g)
    (cap : g ≤ r.b) : Live r.b g (Group r i) := by
  intro p lo v short ok big norm
  let z := PreSurvive.prolong r.b lo g (fun _ => ↑v)
  have start : z lo=↑v := PreSurvive.agree (Nat.le_refl _)
  have step (j : Nat) (l : lo ≤ j) : z (j+1)=Chart.positive r.b g j (z j).toNat := by
    unfold z
    rw [PreSurvive.prolong,if_neg (by omega)]
  have pos (t : Nat) (l : lo ≤ t) : 0 ≤ z t :=
    PreSurvive.covered (hi:=t) (x:=z) tests mem hb price (by omega) ok
      (by have := Nat.pow_pos (n:=2) (by omega : 0 < r.b); unfold clock; omega : lo ≤ clock r.b) (by rw [start]; omega) (by rwa [start])
      (fun j h _ _ => step j h) _ l (Nat.le_refl _)
  refine ⟨fun t => (z t).toNat,by change (z lo).toNat=v; rw [start,Int.toNat_ofNat],?_,?_⟩
  · intro t l
    rw [Int.toNat_of_nonneg (pos _ (by omega)),step t l]
  rw [Int.toNat_of_nonneg (pos _ (Nat.le_refl _)),start]
  exact norm

theorem ready_fast (tests : WideWitness.jobs.all WideWitness.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (price : D.C ≤ ↑g)
    (data : FastRecords r D i g L U N P) (ready : Ready r.b g N P (Group r i)) :
    Physical.Pre.Fast r.b g (Group r i) := by
  obtain ⟨M,all⟩ := ready
  refine ⟨N,buffer r.b+M,?_⟩
  intro h late j _ lt p x allowed norm large steps
  have stage := data.stage h late
  have := stage.price
  obtain ⟨f,actual,eq⟩ := PreMiss.extend tests mem hb price (by omega) allowed norm
    (by omega) steps
  have path : Path r.b g p 0 f :=
    ⟨fun t l => actual.path (lo:=0) (hi:=t+1) t l (by omega),
      actual.phase (lo:=0) (hi:=0) 0 (Nat.le_refl _) (Nat.le_refl _)⟩
  have first := path.step 0 (Nat.le_refl _)
  rw [Chart.positive,digits_zero,show 0+1=1 by rfl] at first
  have := eq 0 (Nat.zero_le _)
  have seen := all allowed (path.advance stage.hb (Nat.zero_le 1)) (by omega)
  have seen0 : Attached r.b N P 0 f := by
    obtain ⟨k,hk,t,_,rest⟩ := seen
    exact ⟨k,hk,t,Nat.zero_le _,rest⟩
  have bound : j*r.b^(h+1) ≤ f ((j+1)*r.b^h) := by
    by_cases last : j+1=r.b
    · have high := near data path allowed (by omega : N ≤ h+1) (Nat.zero_le _)
        (Nat.le_refl 1) (by omega) seen0
      rw [Nat.one_mul,Nat.one_mul,Nat.pow_succ' (n:=h+1)] at high
      have := (data.stage (h+1) (by omega)).smallGap
      have size : PreTerminal.gap r.b U (h+1) < r.b^(h+1) := by
        have := stage.small
        have := PreTerminal.gap_mono r.b U (by omega : h+1 ≤ h+2)
        omega
      rw [show r.b*r.b^(h+1)=j*r.b^(h+1)+r.b^(h+1) by rw [← Nat.succ_mul,Nat.succ_eq_add_one,last]] at high
      rw [last,← Nat.pow_succ' (n:=h),Nat.succ_eq_add_one]
      exact by omega
    have high := near data path allowed late (Nat.zero_le _) (by omega : 1 ≤ j+1)
      (by omega) seen0
    rw [Nat.succ_mul j (r.b^(h+1))] at high
    have := stage.smallGap
    omega
  exact ⟨_,Nat.le_refl _,by rw [← eq _ (Nat.le_refl _)]; omega⟩

end Classification.General.PreFast

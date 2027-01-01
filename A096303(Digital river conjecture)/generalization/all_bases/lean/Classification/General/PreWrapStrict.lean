import Classification.General.PreWrapGain
import Classification.General.PreSurvive

/-! For a nonzero stable phase, every sufficiently high simple target is attained strictly before the clock cut in the high-price range. -/
namespace Classification.General.PreFast.Strict
open PreInner Barrier Reverse
variable {b B i q n t h j r s T : Nat} {x : Nat → Int} {A p L y z : Int}

namespace Below
variable (run : Below b n q A p x) (cost : Range b A)
include run cost

theorem keep (ord : s≤t) (early : t<q*b^(n-1)) (late : q*b^(n-1)+4<s+b)
    (mult : (↑(b-1:Nat):Int)∣L) (le : L≤excess b A s (x s)) :
    L≤excess b A t (x t) := by
  obtain ⟨j,rfl⟩ := Nat.le.dest ord
  clear ord
  induction j with
  | zero => exact le
  | succ j ih =>
    rw [show s+j.succ=s+j+1 by omega] at early ⊢
    exact (run.gain cost early (by omega) mult (ih (by omega))).1

theorem block (fit : s+2*(b/14)≤t) (early : t<q*b^(n-1)) (late : q*b^(n-1)+4<s+b)
    (mult : (↑(b-1:Nat):Int)∣L) (le : L≤excess b A s (x s)) :
    L+↑(b-1:Nat)≤excess b A t (x t) := by
  obtain ⟨j,hj,lt,hit⟩ := good cost.base run.stable s
  have prev := run.keep cost hj (by omega) late mult le
  have next := (run.gain cost (by omega) (by omega) mult prev).2 hit
  exact run.keep cost (by omega) early (by omega) (Int.dvd_add mult (Int.dvd_refl _)) next

theorem impossible : False := by
  have hb := cost.base
  have hn := run.order
  let Q := q*b^(n-1)
  let d := 2*(b/14)
  let s := Q-1-6*d
  have big : b≤Q := Nat.le_trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0<b) (show 1≤n-1 by omega))
    (Nat.le_mul_of_pos_left (b^(n-1)) run.positive)
  have size : 6*d+6≤b := by unfold d;omega
  have start : Q+4<s+b := by unfold s;omega
  have final : s+6*d+1=Q := by unfold s;omega
  have base := run.safe cost (by change s<Q;omega) start
  let D : Int := ↑(b-1:Nat)
  have all (j : Nat) (hj : j≤6) :
      ((j:Int)-4)*D≤excess b A (s+j*d) (x (s+j*d)) := by
    induction j with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero,Int.ofNat_zero,Int.zero_sub] using base
    | succ j ih =>
      have u := Nat.mul_le_mul_right d hj
      rw [Nat.succ_mul] at u ⊢
      have step := run.block cost (s:=s+j*d) (t:=s+(j*d+d)) (by unfold d;omega)
        (by change s+(j*d+d)<Q;omega) (by change Q+4<s+j*d+b;omega)
        (Int.dvd_mul_left _ _) (ih (by omega))
      rw [Int.natCast_succ,show (j:Int)+1-4=((j:Int)-4)+1 by omega,Int.add_mul,Int.one_mul]
      exact step
  have out := all 6 (Nat.le_refl _)
  have miss := run.short (s+6*d) (by change s+6*d<Q;omega)
  have eq : b*(s+6*d)+b=q*b^n := by
    rw [← Nat.mul_succ,show (s+6*d).succ=Q from final,show Q=q*b^(n-1) from rfl,
      Nat.mul_left_comm b q,← Nat.pow_succ',show (n-1).succ=n by omega]
  have ha := cost.upper
  unfold excess D at out
  omega
end Below

theorem reach (cost : Range b A) (deep : 3≤n)
    (pos : 1≤q) (small : q<b) (st : Projection.StableNonzero b p) (start : 0≤x 0)
    (seg : ∀ j<q*b^(n-1), 0≤x j → x (j+1)=Chart.positive b A j (x j).toNat)
    (ph : ∀ j<q*b^(n-1), Chart.Normal b A ⟨j,x j⟩ p) :
    ∃ t<q*b^(n-1), ↑(q*b^n:Nat)≤x t := by
  apply Classical.byContradiction
  intro missed
  let T := q*b^(n-1)
  let z := PreSurvive.prolong b T A x
  have eq (j : Nat) (l : j≤T) : z j=x j := PreSurvive.agree l
  have run : Below b n q A p z := by
    refine ⟨pos,small,deep,st,by rw [eq 0 (Nat.zero_le _)];exact start,?_,?_,?_⟩
    · intro j l;rw [eq _ (Nat.le_of_lt l)]
      exact Int.lt_of_not_ge (fun h => missed ⟨j,l,h⟩)
    · intro j l;rw [eq _ (Nat.le_of_lt l)]
      exact ph j l
    intro j _ live
    by_cases before : j<T
    · rw [eq _ before,eq _ (Nat.le_of_lt before)]
      rw [eq _ (Nat.le_of_lt before)] at live
      exact seg j before live
    change PreSurvive.prolong _ _ _ _ (j+1)=_
    rw [PreSurvive.prolong,if_neg before]
  exact run.impossible cost

end Classification.General.PreFast.Strict

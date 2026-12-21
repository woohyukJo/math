import Classification.Decimal.Gate.Run
import Classification.Decimal.Gate.Physical

namespace Classification.Decimal.Restart
open Ascend Envelope Speed GateBound
variable {m a h i X Y : Nat}

theorem moveTrial (m : Move (10^h) a 1 i X Y) (low : X<2*10^h) :
    Clock.trial D h (a+1) i ((X:Int)-(10^h:Nat))=(Y:Int)-(10^h:Nat) := by
  unfold Move extra at m
  rw [Clock.trial]
  by_cases pos : 10^h≤X
  · have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) (show X-10^h<10^h by omega)
    rw [Nat.add_sub_of_le pos,show D.s (10^h)=1 from D.powSum h] at g
    rw [if_neg (by omega),Nat.add_zero i] at m
    rw [if_pos (by omega),show ((X:Int)-(10^h:Nat)).toNat=X-10^h by omega]
    omega
  have g : D.s (10^h-1-X)+D.s X=9*h := D.complement h X (by change X<10^h;omega)
  rw [if_pos (by omega)] at m
  rw [if_neg (by omega),show (-1-((X:Int)-(10^h:Nat))).toNat=10^h-1-X by omega,
    show D.D=9 from rfl]
  omega

theorem toRepeat (p : Win (10^h) a 1 i X) (small : X<2*10^h) :
    UntilRepeat h (a+1) i ((X:Int)-(10^h:Nat)) := by
  induction p with
  | done _ top => omega
  | @step i X Y m next ih =>
    have time : i<10^h := next.time
    have g := moveTrial m small
    by_cases hit : 2*10^h≤Y
    · exact .hit time (by rw [g];omega)
    apply UntilRepeat.more time (by rw [g];omega)
    rw [g];exact ih (by omega)



/-- The hypothesis with e=0 is enough for the smaller copy.
    The new phase is read directly in the shifted coordinate X. -/
def Every (m a : Nat) := ∀ e i X, i≤10^m → 10^(m+2)≤X →
  Tagged a 0 i X → Win (10^(m+2)) a e i X

theorem recurse (hm : 3≤m) (old : Every (m-1) 2) :
    Middle m 2 := by
  intro i x time high ph
  have b : 2≤3 ∧ 3≤5 := by decide
  obtain ⟨t,z,lim,up,r⟩ := runUp hm time high
  have g := r.phase (tagIff.mpr ph)
  have tag := (shiftedTag (m+1) 2 t z).mp (tagIff.mp g)
  have smaller := old 0 t z lim (by rw [show m-1+2=m+1 by omega];exact up) tag
  rw [show m-1+2=m+1 by omega] at smaller
  obtain ⟨j,y,stop,hit,p⟩ := smaller.plain
  let U := 10^(m+1)
  have price : 2+D.s U=3+D.s 0 := by rw [show D.s U=1 from D.powSum _,D.s_zero]
  obtain ⟨k,w,endTime,top,q⟩ := translate price (fun _ => prefixDigits (Nat.dvd_refl U))
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) p stop hit
  rw [Nat.zero_add] at q top
  have div : 100 ∣ U := Nat.pow_dvd_pow 10 (by omega : 2≤m+1)
  have big : 10^(m+2)=10*U := Nat.pow_succ'
  change k≤U+U at endTime
  change 2*U≤w at top
  have ready : Ready (2*U) k w := ⟨Nat.dvd_mul_left_of_dvd div 2,top,.inl (by omega)⟩
  have pos : 100 ∣ 10^(m+2) := Nat.pow_dvd_pow 10 (by omega : 2≤m+2)
  obtain ⟨f,v,l,reach,last⟩ := fromReady b pos (by omega) ready (q.phase g)
  exact ⟨f,v,l,reach,r.trans (q.trans last)⟩

theorem every (hm : 2≤m) : Every m 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro e i X time high tag
    apply approach (by omega) hm _ time high tag
    intro t x ht short ph
    by_cases eq : m=2
    · subst m
      have := short rfl
      obtain ⟨j,y,hj,top,p⟩ := base (by omega : 10^2+t=100 ∨ 10^2+t=101) ph
      exact finish p hj top
    have large : 3≤m := by omega
    have mid := recurse large (ih (m-1) (by omega) (by omega))
    have start := (shiftedTag m 2 t x).mp ph
    have cap : 2≤2 ∧ 2≤5 := by decide
    have check := Ascend.entry cap ht (tagIff.mpr start)
    apply localTrial cap large mid check _ start
    unfold Ascend.weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem relaunch (hh : 64≤h) : GateBound.Relaunch h := by
  intro i x time small tag
  have big : 300*h+600<10^h := Reverse.growth D h (by omega)
  have eq : h-2+2=h := by omega
  have g := every (by omega : 2≤h-2) 1 i (10^h+x) time
    (by rw [eq];omega) ((prefixTag _ _ _ _).mpr tag)
  rw [eq] at g
  have p := toRepeat g (by omega)
  rw [show ((10^h+x:Nat):Int)-(10^h:Nat)=(x:Int) by omega] at p
  exact p

end Classification.Decimal.Restart

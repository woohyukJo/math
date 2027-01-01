import Classification.General.PreOuterReturn
import Classification.General.PreResetInnerLaw

/-! Above the final time prefix the last hit word gives an inner signed trace. No equations beyond the final input are required. -/
namespace Classification.General.Physical.Pre.Outer
open PreLong Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}
variable {a : Int} {wds : Nat → Nat → Nat}

def shifted (b H : Nat) (x : Nat → Nat) (t : Nat) :=
  (x ((b-1)*b^(H-1)+t):Int)-↑(b^H:Nat)

theorem full (R : Cost b H) : (b-1)*b^(H-1)+b^(H-1)=b^H := by
  have := R.base
  have := R.positive
  rw [← Nat.succ_mul,show (b-1).succ=b by omega,← Nat.pow_succ',show (H-1).succ=H by omega]

theorem signed_digit (R : Cost b H) (small : C*H < b^H)
    (hi : t < b^(H-1)) (top : x ((b-1)*b^(H-1)+t) ≤ b^H+C*H)
    (step : (x ((b-1)*b^(H-1)+t+1):Int) =
      Chart.positive b ((g:Int)-d) ((b-1)*b^(H-1)+t) (x ((b-1)*b^(H-1)+t))) :
    shifted b H x (t+1) =
      PreResetInner.step b H (PreResetInner.coeff b g d) t (shifted b H x t) := by
  have hb := R.base
  have base : 2 ≤ b := by omega
  let i := (b-1)*b^(H-1)+t
  unfold Chart.positive at step
  rw [digits_prefix base _ _ _ hi,digits_small base (b-1) (by omega),Int.ofNat_add] at step
  unfold shifted PreResetInner.step PreResetInner.coeff
  rw [← Nat.add_assoc]
  split
  · rename_i pos
    have low : b^H ≤ x i := by unfold i;omega
    have upper : x i-b^H < b^H := by unfold i;omega
    have dig := digits_prefix base 1 H _ upper
    rw [Nat.one_mul,Nat.add_sub_of_le low,digits_small base 1 base] at dig
    rw [Chart.positive,show ((x ((b-1)*b^(H-1)+t):Int)-↑(b^H:Nat)).toNat=x i-b^H by unfold i;omega]
    unfold i at *
    omega
  have dig := digits_complement base H (x i) (by unfold i;omega)
  rw [show (-1-((x ((b-1)*b^(H-1)+t):Int)-↑(b^H:Nat))).toNat=b^H-1-x i by unfold i;omega]
  unfold i at *
  omega

theorem signed_tag (R : Cost b H)
    (phase : Chart.Normal b ((g:Int)-d) ⟨(b-1)*b^(H-1)+t,↑(x ((b-1)*b^(H-1)+t))⟩ p) :
    Chart.Normal b (PreResetInner.coeff b g d) ⟨t,shifted b H x t⟩
      ((2:Int)^((b-1)*b^(H-1))*p) := by
  have hb := R.base
  have base : 2 ≤ b := by omega
  have sub := ExitEval.digit_dvd base (1*b^H)
  rw [digits_shift base,digits_small base _ base,Nat.one_mul] at sub
  have multiple : (↑(b-1:Nat):Int) ∣ ↑((b-1)*b^(H-1):Nat) := ⟨_,Int.ofNat_mul _ _⟩
  have add (m n : Nat) : (2:Int)^(m+n)=2^m*2^n := by
    rw [← Int.ofNat_two,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_pow,
      Nat.pow_add,Int.ofNat_mul]
  simp only [Chart.Normal,add] at phase ⊢
  rw [← Int.mul_assoc,Int.mul_comm ((2:Int)^t),← phase,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  simp only [Chart.phase,shifted,PreResetInner.coeff]
  have same := Int.dvd_sub (Int.dvd_add sub multiple) (Int.dvd_refl (↑(b-1:Nat):Int))
  apply Int.dvd_trans same
  have eq : (↑(1:Nat):Int)-↑(b^H:Nat)+↑((b-1)*b^(H-1):Nat)-↑(b-1:Nat) =
     (x ((b-1)*b^(H-1)+t):Int)-↑(b^H:Nat)-t+((g:Int)-d+1-↑(b-1:Nat))-1-
      ((x ((b-1)*b^(H-1)+t):Int)-↑((b-1)*b^(H-1)+t:Nat) + ((g:Int)-d)-1) := by omega
  rw [eq]
  exact Int.dvd_refl _


theorem trace (R : Cost b H) (small : C*H < b^H)
    (price : -↑b+1 ≤ (g:Int)-d)
    (pass : Punctual b H g allow) (rot : Rotates (b^(H-1)) allow)
    (run : Run b H g L n A allow wds)
    (last : Last b H g n C A wds d s) (amount : d+4 ≤ b) :
    PreResetInner.Trace b H g d C allow (shifted b H (wds (d+2))) := by
  let x := wds (d+2)
  let z := (b-1)*b^(H-1)
  have hb := R.base
  have eq : z+b^(H-1)=b^H := full R
  have word : Word b H L ((g:Int)-d) allow x := by
    rw [show (g:Int)-d=g+2-↑(d+2:Nat) by omega]
    exact run.word _ last.index
  obtain ⟨v,past,upper,hit⟩ := return_to_level R word rot pass
    (Nat.lt_of_le_of_lt (Nat.zero_le _) last.after) last.before amount last.hit
    (fun _ l u => (last.tail _ l u).2) run.bottom
  have normal := word.ordinary (s:=v) (Nat.le_refl _)
    (fun i l u => (last.tail _ (by omega) (by omega)).2)
  have atZ (t : Nat) (lt : t < b^(H-1)) : v ≤ z+t ∧ z+t < b^H := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro t _ lt
    obtain ⟨l,u⟩ := atZ t lt
    have floor : b^H ≤ x v + ((b-1)*H+b) := Nat.le_trans hit (Nat.le_add_right _ _)
    have := retain hb (by omega) l (Nat.le_of_lt u)
      (normal.restrict (Nat.le_refl _) (Nat.le_of_lt u)) (Nat.le_refl _) floor R.tight
    change -↑((b-1)*H:Nat)-↑(H/1000:Nat) ≤ (x (z+t):Int)-↑(b^H:Nat)
    omega
  · intro t _ lt
    obtain ⟨l,u⟩ := atZ t lt
    have top : x (z+t) ≤ b^H+C*H := (last.tail _ (by omega) (by omega)).1
    change (x (z+t):Int)-↑(b^H:Nat) ≤ ↑(C*H:Nat)
    omega
  · intro t _ lt
    obtain ⟨l,u⟩ := atZ t lt
    exact signed_digit R small lt (last.tail (z+t) (by omega) (by omega)).1
      (normal _ l u)
  obtain ⟨p,ok,phase⟩ := word.phase
  refine ⟨_,rot z (Nat.dvd_mul_left _ _) _ ok,?_⟩
  intro t _ lt
  exact signed_tag R (phase _ (Nat.zero_le _) (Nat.le_of_lt (atZ t lt).2))

end Classification.General.Physical.Pre.Outer

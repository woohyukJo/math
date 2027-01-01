import Classification.General.PreLong
import Classification.General.PreOuterGuard
import Classification.General.PrePivot

/-! After the last hit, remove independent spatial and clock digits. The ordinary fast test forces the next full spatial level with a whole clock cell to spare. -/
namespace Classification.General.Physical.Pre.Outer
open PreLong Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}
variable {a : Int} {wds : Nat → Nat → Nat}

def Punctual (b H g : Nat) (allow : Int → Prop) :=
  ∀ {x : Nat → Nat} {p : Int}, b^(H-1) ≤ x 0 →
    ExactPortion b g 0 (3*b^(H-2)) x → allow p → PortionPhase b g 0 (3*b^(H-2)) x p →
      ∃ t ≤ 3*b^(H-2), 2*b^(H-1) ≤ x t

theorem punctual (hb : 128 ≤ b) (pass : Fast b g allow) :
    ∃ N, ∀ H ≥ N, Punctual b H g allow := by
  obtain ⟨N,M,reach⟩ := pass
  refine ⟨N+M+3,?_⟩
  intro H h x p init path ok tag
  have := pow_grows (by omega : 2 ≤ b) (H-1)
  have large : (M:Int) ≤ ↑(x 0) := by omega
  have run (t : Nat) (ht : t < 3*b^(H-2)) (_ : 0 ≤ (x t:Int)) :
      (x (t+1):Int)=Chart.positive b g t (x t:Int).toNat := by
    rw [Int.toNat_ofNat]
    exact path _ (Nat.zero_le _) ht
  obtain ⟨t,h₁,h₂⟩ := reach (H-2) (by omega) 2 (by decide) (by omega) p
    (fun i => ↑(x i)) ok (tag _ (Nat.le_refl _) (Nat.zero_le _)) large run
  rw [show H-2+1=H-1 by omega] at h₂
  exact ⟨t,h₁,Int.ofNat_le.mp h₂⟩

theorem near (R : Cost b H) (word : Word b H L a allow x)
    (start : 0 < s) (past : s < t) (stop : t ≤ b^H) (price : -↑b+1 ≤ a)
    (hit : pivotHeight b H ≤ x s)
    (tail : ∀ i, s < i → i ≤ t → x i < pivotHeight b H)
    (low : 10*b^H ≤ 10*L+8*b^(H-1)) :
    (b-1)*b^(H-1) ≤ x t := by
  have hb := R.base
  have hs := R.positive
  have bill := R.room
  have reset := word.step s (by omega)
  simp only [update,if_neg (Nat.not_lt.mpr hit),if_neg (Nat.ne_of_gt start),Chart.positive] at reset
  have := digits_power_bound (by omega : 2 ≤ b) (by omega : s-1 < b^H)
  let F := b^H-L+((b-1)*H+b)
  have init : b^H ≤ x (s+1)+F := by unfold F;omega
  have below := word.ordinary stop (fun i l u => tail i l (Nat.le_of_lt u))
    (s:=s+1)
  have floor : (b-1)*H+b ≤ F := by unfold F;omega
  have endAt := retain hb (by omega) past stop below floor init (R.bound _ floor)
  have full : (b-1)*b^(H-1)+b^(H-1)=b^H := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega,← Nat.pow_succ',
      show (H-1).succ=H by omega]
  unfold F at endAt
  omega

theorem return_to_level (R : Cost b H) (word : Word b H L ((g:Int)-d) allow x)
    (rot : Rotates (b^(H-1)) allow) (pass : Punctual b H g allow)
    (start : 0 < s) (early : s ≤ (b-3-d)*b^(H-1)) (amount : d+4 ≤ b)
    (hit : pivotHeight b H ≤ x s)
    (tail : ∀ i, s < i → i ≤ b^H → x i < pivotHeight b H)
    (low : 10*b^H ≤ 10*L+8*b^(H-1)) :
    ∃ t, s < t ∧ t+b^(H-1) ≤ b^H ∧ b^H ≤ x t := by
  have hb := R.base
  have hs := R.positive
  have width : b*b^(H-1)=b^H := by rw [← Nat.pow_succ',show (H-1).succ=H by omega]
  let q := b-2-d
  let V := q*b^(H-1)
  let T := V+3*b^(H-2)
  have pre : s < V := Nat.lt_of_le_of_lt early
    (Nat.mul_lt_mul_of_pos_right (by unfold q;omega) (Nat.pow_pos (by omega : 0 < b)))
  have short : 3*b^(H-2) ≤ b^(H-1) := by
    have := Nat.mul_le_mul_right (b^(H-2)) (by omega : 3 ≤ b)
    rwa [← Nat.pow_succ',show (H-2).succ=H-1 by omega] at this
  have endAt : T+b^(H-1) ≤ b^H := by
    have := Nat.mul_le_mul_right (b^(H-1)) (by unfold q;omega : q+2 ≤ b)
    rw [Nat.add_mul,width] at this
    unfold T V;omega
  have order : V ≤ T := Nat.le_add_right _ _
  have top (t : Nat) (l : V ≤ t) (u : t ≤ T) : (b-1)*b^(H-1) ≤ x t :=
    near R word start (by omega) (by omega) (by omega) hit
      (fun i hi ui => tail i hi (by omega)) low
  apply Classical.byContradiction
  intro bad
  have under (t : Nat) (l : V ≤ t) (u : t ≤ T) : x t < b^H :=
    Nat.lt_of_not_ge (fun over => bad ⟨t,by omega,by omega,over⟩)
  have above (t : Nat) (l : V ≤ t) (u : t ≤ T) : (b-2)*b^(H-1) ≤ x t :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (top _ l u)
  have run := word.ordinary (s:=V) (by omega : T ≤ b^H)
    (fun i a e => tail i (by omega) (by omega))
  obtain ⟨p,ok,phase⟩ := word.phase
  obtain ⟨trial,label⟩ := pivot (s:=q) (J:=b-2) (h:=H) (by omega : 2 ≤ b) (by omega)
    (by unfold q;omega) (by omega) (Nat.le_refl V) order (by omega)
    run (phase.restrict (Nat.zero_le _) (by omega)) above
    (fun t l u => under t l (Nat.le_of_lt u))
  have fee : (g:Int)-d+↑(b-2:Nat)-q = g := by unfold q;omega
  have clock : T-q*b^(H-1)=3*b^(H-2) := by unfold T V;omega
  have beginning : V-q*b^(H-1)=0 := Nat.sub_self _
  rw [fee,clock,beginning] at label trial
  have norm := rot _ (Nat.dvd_mul_left _ q) _ ok
  have init : b^(H-1) ≤ drop V ((b-2)*b^(H-1)) x 0 := by
    have a := top _ (Nat.le_refl V) order
    rw [show b-1=(b-2)+1 by omega,Nat.succ_mul] at a
    rw [drop,Nat.add_zero]
    omega
  obtain ⟨t,l,u⟩ := pass init trial norm label
  have := under (V+t) (by omega) (by unfold T;omega)
  have all : (b-2)*b^(H-1)+2*b^(H-1)=b^H := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ b),width]
  have := Nat.pow_pos (n:=H-1) (by omega : 0 < b)
  unfold drop at u
  omega

end Classification.General.Physical.Pre.Outer

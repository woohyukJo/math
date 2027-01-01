import Classification.General.PreOuterEnd
import Classification.General.PreLongLaw
import Classification.General.PreResetInnerLaw

/-! Uniform finite images for the long reset program. The list can be chosen before the long reset height is specified. -/
namespace Classification.General.Physical.Pre.Outer
open PreLong Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}
variable {a : Int} {wds : Nat → Nat → Nat}

def captureList (b H g : Nat) (ys : List Int) :=
  (images b H g ys).filter (fun w => decide (w < pivotHeight b H))

theorem capture (R : Cost b H) (small : C*H < b^H) (src : PreShort.Input b g K A allow)
    (pass : Punctual b H g allow) (run : Run b H g L n A allow wds)
    (last : Last b H g n C A wds d s)
    {ys : List Int} (cover : ∀ d, d+4 ≤ 3*b/5 → ∀ z,
      PreResetInner.Trace b H g d C allow z → z (b^(H-1)) ∈ ys) :
    wds n (b^H) ∈ captureList b H g ys ∧ L+b ≤ wds n (b^H) := by
  have hb := R.base
  have big := R.positive
  have margin := R.room
  have idx := last.index
  have size := run.last
  unfold span at size
  have := src.span
  have len : n+2 ≤ 3*b/5 := by omega
  have amount : d+4 ≤ b := by omega
  let x := wds (d+2)
  have price : -↑b+1 ≤ (g:Int)-d := by omega
  have rot := src.rot (H-1) (by omega)
  have word : Word b H L ((g:Int)-d) allow x := by
    rw [show (g:Int)-d=g+2-↑(d+2:Nat) by omega]
    exact run.word _ idx
  have got := cover d (by omega) _ (trace R small price pass rot run last amount)
  rw [shifted,full R] at got
  obtain ⟨t,lo,hi,hit⟩ := return_to_level R word rot pass
    (Nat.lt_of_le_of_lt (Nat.zero_le _) last.after) last.before amount last.hit
    (fun _ l u => (last.tail _ l u).2) run.bottom
  have below := word.ordinary (s:=t) (Nat.le_refl _)
    (fun i l u => (last.tail _ (by omega) (by omega)).2)
  have lower := retain hb (by omega) (by omega : t ≤ b^H) (Nat.le_refl _) below
    (Nat.le_refl _) (Nat.le_trans hit (Nat.le_add_right _ _)) R.tight
  change b^H ≤ wds (d+2) (b^H)+((b-1)*H+H/1000) at lower
  let k := n-(d+2)
  have eq : d+2+k=n := by unfold k;omega
  obtain ⟨value,under,endBound⟩ := output R run last (by omega) k (Nat.le_of_eq eq)
  rw [eq] at value under endBound
  constructor
  · refine List.mem_filter.mpr ⟨?_,decide_eq_true under⟩
    have hk : k < b := by omega
    refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨k,List.mem_range.mpr hk,List.mem_map.mpr ⟨_,got,?_⟩⟩⟩
    rw [finish,Int.sub_add_cancel,Int.toNat_ofNat]
    exact value.symm
  have := Nat.le_mul_of_pos_left H (by omega : 0 < b-1)
  have left := endBound (by omega)
  have bound := Nat.mul_le_mul_right ((b-1)*H+b)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ b))
  have := R.margin
  have := run.top
  rw [Nat.mul_left_comm (2^k) 2] at left
  omega

def UniformImage (b g : Nat) (c : Int) (allow : Int → Prop) :=
  ∃ B N, ∀ l H, N ≤ l → N ≤ H → Scale.Good b l H →
    ∃ xs : List Nat, xs.length ≤ B ∧ (∀ w ∈ xs, w < pivotHeight b H) ∧
      ∀ L n x, Run b H g L n c allow x → x n (b^H) ∈ xs ∧ L+b ≤ x n (b^H)

theorem uniform_image (src : PreShort.Input b g K A allow) : UniformImage b g A allow := by
  have hb := src.base
  obtain ⟨C,N,atLast⟩ := PreLong.law src
  obtain ⟨B,M,image⟩ := PreResetInner.law src C
  obtain ⟨T,pass⟩ := punctual hb src.pass
  obtain ⟨J,cost⟩ := costs hb
  obtain ⟨P,space⟩ := affine_pow (by omega : 2 ≤ b) C 0
  refine ⟨b*(b*B),N+M+T+J+P,?_⟩
  intro l H hl hH inner
  let L := Scale.inner b l-(b-1)*H
  have short : PreResetInner.Scale b l H L := by
    unfold Scale.Good at inner
    unfold PreResetInner.Scale PreShort.Window PreShort.pivot L
    unfold Scale.inner at *
    omega
  obtain ⟨ys,lim,all⟩ := image l (by omega) H L short
  refine ⟨captureList b H g ys,?_,fun w hit => of_decide_eq_true (List.mem_filter.mp hit).2,?_⟩
  · unfold captureList
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [length]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)
  intro u n x run
  obtain ⟨d,s,last⟩ := atLast H (by omega) u n x run
  exact capture (cost H (by omega)) (by simpa only [Nat.add_zero] using space H (by omega))
    src (pass H (by omega)) run last all

end Classification.General.Physical.Pre.Outer

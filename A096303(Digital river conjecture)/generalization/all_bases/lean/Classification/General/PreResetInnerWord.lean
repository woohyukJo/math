import Classification.General.PreResetInnerWindow

/-! Exact translation of the four short blocks. The discarded time
prefix changes the comparison coefficient by its digit sum, and
rotates the normalized phase by the corresponding absolute clock. -/
namespace Classification.General.PreResetInner

variable {b l h L M d j t g K : Nat} {a p : Int} {allow : Int → Prop} {z : Nat → Int}

theorem Ready.prefix (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3) :
    digits b (clock b l h d j) + ((b-9)+2+d-j) = (b-1)*(h-1-l) := by
  have hb' : 2 ≤ b := by have := r.base; omega
  have field := r.field
  have size := (v_size r.base hd).2
  rw [clock,digits_shift hb',head,← v_digits r.base hd hj]
  exact digits_complement hb' _ _ (by omega)

theorem Ready.adjust (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5) (hj : j ≤ 3) (g : Nat) :
    coeff b g d - digits b (clock b l h d j) + ↑(PreShort.pivot b l) =
        ↑g + ↑(3-j : Nat) + ↑L ∧
    (↑g : Int) + ↑(3-j : Nat) - coeff b g d + ↑(b-9 : Nat) +
        ↑(digits b (clock b l h d j)) = ↑((b-1)*(h-l) : Nat) := by
  have price := r.prefix hd hj
  have := r.scale.2
  have := r.base
  have := r.huge
  have e : (b-1)*(h-1-l)+(b-1)+(b-1)*l=(b-1)*h := by
    rw [← Nat.mul_succ, ← Nat.mul_add,show (h-1-l).succ+l=h by omega]
  have e' : (b-1)*(h-l)+(b-1)*l=(b-1)*h := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  unfold coeff
  omega

theorem Ready.update (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (path : Trace b h g d M allow z) (hj : j ≤ 3) (ht : t < b^l) :
    (word b l h d j z (t+1) : Int) =
      PreShort.step b l g (3-j) L t (word b l h d j z t) := by
  have hb := r.base
  have hb' : 2 ≤ b := by omega
  have before := (r.local_value hd path hj (Nat.le_of_lt ht)).1
  have next := (r.local_value hd path hj (t := t+1) ht).1
  rw [← Nat.add_assoc] at next
  obtain ⟨left,right⟩ := r.inside hd hj (Nat.le_of_lt ht)
  have move := path.move _ left right
  have time : digits b (clock b l h d j+t) = digits b (clock b l h d j)+digits b t := by
    rw [clock,digits_shift hb',digits_prefix hb' _ _ _ ht]
  simp only [step,Chart.positive,time] at move
  have adjust := (r.adjust hd hj g).1
  have scale := r.scale.2
  by_cases low : word b l h d j z t < PreShort.pivot b l
  · have neg : z (clock b l h d j+t) < 0 := by omega
    have calcDigit := complement hb' (by omega : b-9 < b) low
    have cmp : (-1-z (clock b l h d j+t)).toNat =
        PreShort.pivot b l-1-word b l h d j z t := by omega
    change digits b (PreShort.pivot b l-1-word b l h d j z t)+digits b (word b l h d j z t) =
      b-9-1+(b-1)*l at calcDigit
    rw [if_neg (by omega),cmp] at move
    rw [PreShort.step,if_pos low,Chart.positive]
    omega
  have pos : 0 ≤ z (clock b l h d j+t) := by omega
  have same : (z (clock b l h d j+t)).toNat =
      word b l h d j z t-PreShort.pivot b l := by omega
  rw [if_pos pos,same] at move
  rw [PreShort.step,if_neg low,Chart.positive]
  omega

private theorem digit (hb : 2 ≤ b) (x : Nat) : (↑(b-1 : Nat) : Int) ∣ (x : Int)-digits b x := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,digits_mod hb]

theorem Ready.normal (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (path : Trace b h g d M allow z) (hj : j ≤ 3) (ht : t ≤ b^l)
    (tag : Chart.Normal b (coeff b g d) ⟨clock b l h d j+t,z (clock b l h d j+t)⟩ p) :
    Chart.Normal b (↑g+↑(3-j : Nat)) ⟨t,↑(word b l h d j z t)⟩
      ((2 : Int)^(clock b l h d j)*p) := by
  have hb := r.base
  have hb' : 2 ≤ b := by omega
  let T := clock b l h d j
  have match' : Chart.phase (↑g+↑(3-j : Nat)) ⟨t,↑(word b l h d j z t)⟩ % ↑(b-1 : Nat) =
      Chart.phase (coeff b g d) ⟨T+t,z (T+t)⟩ % ↑(b-1 : Nat) := by
    have origin := (r.local_value hd path hj ht).1
    have cost := (r.adjust hd hj g).2
    have value : digits b (PreShort.pivot b l) = b-9 := by
      rw [PreShort.pivot,digits_shift hb',digits_small hb' _ (by omega)]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [show Chart.phase (↑g+↑(3-j : Nat)) ⟨t,↑(word b l h d j z t)⟩ -
        Chart.phase (coeff b g d) ⟨T+t,z (T+t)⟩ =
        ((↑(PreShort.pivot b l) : Int)-digits b (PreShort.pivot b l))+
        ((T : Int)-digits b T)+↑((b-1)*(h-l) : Nat) by
          simp only [Chart.phase,value,T]
          omega]
    exact Int.dvd_add (Int.dvd_add (digit hb' _) (digit hb' _))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  have exp : (2 : Int)^(T+t) = 2^t*2^T := by
    have e := congrArg (fun n : Nat => (n : Int))
      (show (2 : Nat)^(T+t) = 2^t*2^T by rw [← Nat.pow_add,Nat.add_comm])
    simpa only [Int.ofNat_mul,Int.natCast_pow,Int.ofNat_two] using e
  unfold Chart.Normal at tag ⊢
  rw [match',tag]
  dsimp only
  change (2 : Int)^(T+t)*p % ↑(b-1 : Nat) = (2 : Int)^t*(2^T*p) % ↑(b-1 : Nat)
  rw [exp,Int.mul_assoc]

theorem Ready.block (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (src : PreShort.Input b g K a allow) (path : Trace b h g d M allow z) (hj : j ≤ 3) :
    PreShort.Word b l g (3-j) L allow (word b l h d j z) := by
  obtain ⟨p,ok,phase⟩ := path.phase
  have div : b^l ∣ clock b l h d j := Nat.dvd_mul_left _ _
  refine ⟨fun t ht => r.update hd path hj ht,_,src.rot l r.long _ div p ok,?_⟩
  intro t _ ht
  obtain ⟨left,right⟩ := r.inside hd hj ht
  exact r.normal hd path hj ht (phase _ left right)

end Classification.General.PreResetInner

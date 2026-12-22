import Classification.Lag.Power
import Classification.Lag.SmallData

namespace Classification.Octal.Lag
open Envelope

namespace Upper
attribute [local irreducible] scan

variable {H V W N i j q x y z : Nat}

theorem sumSix (hi : z<262144) : O.s z=dig z+z/32768 := by
  have f (v : Nat) : O.s v=O.s (v/8)+v%8 := O.s_div v
  rw [f z,f (z/8),f (z/8/8),f (z/8/8/8),f (z/8/8/8/8),
    O.small (z/8/8/8/8/8) (by change _<8;omega)]
  unfold dig;omega

theorem cap (le : x≤z) (eq : x%7=z%7) (hi : z<262144) :
    x+O.s x≤ceiling z := by
  unfold ceiling
  by_cases together : x/512=z/512
  · have b := sameBlock le eq together
    rw [sumSix hi] at b
    omega
  have : O.s x≤42 := O.lowDigits 6 _ (by change x<262144;omega)
  omega

theorem upperStep (hi : i<32768) (small : z<262144) (le : x≤z) (ph : phase 3 0 i x=q)
    (rule : y+O.s i≤x+O.s x+3) : y≤step i q z := by
  let v := z-(z+3+q+6*(i+1))%7
  have cut : x≤v ∧ x%7=v%7 := by unfold v;unfold phase at ph;omega
  have t := cap cut.1 cut.2 (by unfold v;omega)
  unfold v at t
  rw [step,← digEq i hi];omega

/-- Doubling permutes the three phases. The three initial ceilings
    therefore supply a ceiling at the beginning of any suffix. -/
theorem suffix (ok : check N H V W=true) (time : i≤N) (tag : octLabel q=1) (lt : q<7) :
    ∃ v, scan H V W (N-i) i q v=true := by
  induction i generalizing q with
  | zero =>
    rw [check,List.all_eq_true] at ok
    refine ⟨H,ok q ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold octLabel at tag
    split at tag <;> first | omega | (split at tag <;> omega)
  | succ i ih =>
    let prev := 4*q%7
    have id : 2*prev%7=q := by unfold prev;omega
    have prevTag : octLabel prev=1 := by
      have t := table8.stable ⟨prev,by unfold prev;omega⟩
      change octLabel (2*prev%7)=octLabel prev at t
      rw [id] at t;exact t.symm.trans tag
    obtain ⟨v,g⟩ := ih (by omega) prevTag (by unfold prev;omega)
    rw [show N-i=N-(i+1)+1 by omega,scan,Bool.and_eq_true,id] at g
    exact ⟨_,g.2⟩

theorem sound (ok : check N H V W=true) (len : N≤32768) (low : H≤W)
    (high : W≤V) (size : V<262144) : Bound 2 3 0 N H V W := by
  intro i j x y time start tag path
  suffices covers : ∃ v, scan H V W (N-j) j (phase 3 0 j y) v=true ∧ y≤max H v by
    obtain ⟨v,g,b⟩ := covers
    by_cases last : j=N
    · rw [show N-j=0 by omega,scan,decide_eq_true_eq] at g
      omega
    rw [show N-j=N-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at g
    omega
  induction path with
  | start =>
    obtain ⟨v,g⟩ := suffix ok time tag (Nat.mod_lt _ (by decide))
    exact ⟨v,g,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨t,g,b⟩ := ih (by omega)
    rw [show N-k=N-(k+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at g
    have top := upperStep (by omega : k<32768) (by omega) b
      (q:=phase 3 0 k v) rfl (y:=w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

/-- A translated 512-clock block with position origin eight times
    its clock origin. The equal prefix weights preserve coefficient 3. -/
theorem tile (t : Nat) (ht : t≤39) :
    Block 2 3 0 (8192+t*512) 512 (65536+t*4096) 64 4096 4096 := by
  let q := 16+t
  have digit : O.s (q*4096)=O.s q := by
    have g : O.s (q*4096+0)=O.s q+O.s 0 := O.prefixSum q 4 0 (O.pow_pos _)
    simpa only [Nat.add_zero,O.s_zero] using g
  rw [show 8192+t*512=q*8^3 by unfold q;omega,show 65536+t*4096=q*4096 by unfold q;omega]
  apply translate (n:=3) (c':=3) (d':=0) _ _ (sound tileCheck (by decide) (by decide)
    (by decide) (by decide))
  · rw [digit];omega
  intro z hz
  have : O.s z≤42 := O.lowDigits 6 z (by change z<262144;unfold q at *;omega)
  omega

end Upper

theorem three : ShortPeak 3 := by
  intro i x y small tag path
  exact (Upper.sound Upper.smallCheck (by decide) (by decide) (by decide)
    (by decide) (Nat.le_refl _) small tag (fromPath path)).1

theorem four : ShortPeak 4 := by
  intro i x y small tag path
  have t := fromPath path
  change Track 3 0 i x 28672 y at t
  change x≤28672 at small
  change y≤229376
  have last := concat (R:=4096) (by decide) Upper.tile
  by_cases late : 8192≤i
  · have b := last late (by decide) (by omega) tag t
    omega
  obtain ⟨z,p,q⟩ := t.cutAt (by omega : i≤8192) (by decide)
  have mid : z≤65600 := (Upper.sound Upper.startCheck (by decide) (by decide) (by decide)
    (by decide) (Nat.le_refl _) small tag p).2 rfl
  have b := last (Nat.le_refl _) (by decide) (by omega) (p.tagged tag) q
  omega

end Classification.Octal.Lag

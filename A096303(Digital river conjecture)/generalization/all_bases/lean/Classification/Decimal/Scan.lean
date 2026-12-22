import Classification.Decimal.ScanData
import Classification.Decimal.Track

namespace Classification.Decimal.Envelope

variable {x y z i v q c H d j k : Nat}

theorem sameBlock (le : x≤z) (same : x%9=z%9) (hi : x/1000=z/1000) :
    x+D.s x≤z+D.s z := by
  have ph : D.EqD (x%1000:Nat) (z%1000:Nat) := by
    refine ⟨((x/9:Nat):Int)-((z/9:Nat):Int),?_⟩
    change ((_ : Nat):Int)=_+9*_
    omega
  have localBound : x%1000+D.s (x%1000)≤z%1000+D.s (z%1000) :=
    D.monotone ph (by omega) (by change _<1000;omega)
  have eq (w : Nat) : D.s w=D.s (w/1000)+D.s (w%1000) := D.splitDigit w 3
  rw [eq x,eq z,hi]
  omega

/-- Among inputs congruent to z only the two block ends matter.
    The next earlier block is too far away even at maximal digit sum. -/
theorem dominates (le : x≤z) (same : x%9=z%9) (small : z<20000) :
    x+D.s x≤score z := by
  have low : prior z≤z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases h : x/1000=z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1=z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000=prior z/1000 := by rw [prev];omega
    have label : z%9=prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have := (show D.s x≤45 from D.lowDigits 5 _ (by change _<100000;omega))
  omega

theorem attained (z : Nat) (small : z<20000) :
    ∃ x≤z, x%9=z%9 ∧ x+D.s x=score z := by
  have low : prior z≤z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases e : prior z+D.s (prior z)≤z+D.s z
  · exact ⟨z,Nat.le_refl _,rfl,(Nat.max_eq_left e).symm⟩
  have large : 1000≤z := by
    by_cases h : z<1000
    · rw [show prior z=0 by unfold prior;omega,D.s_zero] at e
      omega
    omega
  exact ⟨prior z,low,by unfold prior;omega,(Nat.max_eq_right (by omega)).symm⟩

theorem boundStepSpec (small : max H v<20000) (le : x≤max H v) (hi : i<10000)
    (ph : phase c 0 i x=q) (step : y+D.s i≤x+D.s x+c) :
    y≤boundStep c H i q v := by
  let z := cut (max H v) c i q
  have h : z≤max H v := Nat.sub_le _ _
  have exactCut : x≤z ∧ x%9=z%9 := by
    unfold z cut
    unfold phase at ph
    omega
  have up := dominates exactCut.1 exactCut.2 (by omega)
  unfold boundStep
  rw [← digEq i (by omega)]
  unfold z at up
  omega

/-- Reduce the extra clock cost d by translating the position by d mod 9.
    A path ending above the translation has stayed above it throughout. -/
theorem shiftPhase (le : d%9≤x) :
    phase c (k+d) i x=phase c k i (x-d%9) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c (k+d) i x j y) (last : d%9≤y) :
    d%9≤x ∧ Track c k i (x-d%9) j (y-d%9) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%9≤d := Nat.mod_le _ _
    have input : d%9≤v := by have := D.s_self v;omega
    have digits := D.addSmall (v-d%9) (d%9)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

attribute [local irreducible] run

variable {V W : Nat}

/-- Each admissible phase has an admissible predecessor, obtained by
    multiplying by five modulo nine. -/
theorem suffix (checked : test c H V W=true)
    (tag : q%3≠0) (lim : q<9) (time : i≤10000) :
    ∃ b, run c H V W (10000-i) i q b=true := by
  induction i generalizing q with
  | zero =>
    rw [test,List.all_eq_true] at checked
    refine ⟨H,checked q ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9=q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:=prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,run,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

theorem follow (checked : test c H V W=true) (hV : H≤V) (lim : V<20000)
    (time : j≤10000) (hx : x≤H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    ∃ b, run c H V W (10000-j) j (phase c 0 j y) b=true ∧
      y≤max H b ∧ (i<j → y≤b) := by
  induction path with
  | start =>
    obtain ⟨b,g⟩ := suffix checked tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨b,g,t,_⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
    have top := boundStepSpec (H:=H) (v:=b) (by omega) t
      (by omega : k<10000) (q:=phase c 0 k v) rfl (y:=w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _),fun _ => top⟩

theorem sound (checked : test c H V W=true) (hV : H≤V) (wV : W≤V) (lim : V<20000)
    (time : j≤10000) (hx : x≤H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    y≤V ∧ (j=10000 → i<j → y≤W) := by
  obtain ⟨b,g,top,last⟩ := follow checked hV lim time hx tag path
  by_cases e : j=10000
  · rw [show 10000-j=0 by omega,run,decide_eq_true_eq] at g
    exact ⟨by omega,fun _ u => Nat.le_trans (last u) g⟩
  rw [show 10000-j=10000-(j+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨by omega,by omega⟩

theorem terminal : Bound 2 0 10000 240 19999 10000 := by
  intro i j x y time hx tag path
  have b := sound fast (by decide) (by decide) (by decide) time hx tag path
  refine ⟨b.1,?_⟩
  intro e
  by_cases u : i<j
  · exact b.2 e u
  have := path.time
  rw [path.same (by omega)];omega

theorem weak (d : Nat) : Bound 1 d 10000 240 1330 240 := by
  intro i j x y time hx tag path
  by_cases small : y<d%9
  · omega
  have h := path.time
  by_cases same : i=j
  · rw [path.same same.symm];omega
  rw [← Nat.zero_add d] at path tag
  obtain ⟨le,p⟩ := shiftPath (by omega) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := sound slow (by decide) (by decide) (by decide) time (by omega) tag p
  exact ⟨by omega,fun e => by have := b.2 e (by omega);omega⟩

end Classification.Decimal.Envelope

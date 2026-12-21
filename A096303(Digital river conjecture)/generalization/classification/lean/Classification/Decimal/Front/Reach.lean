import Classification.Decimal.Gate.Wide

namespace Classification.Decimal.GateBound

open Clock Ascend

/-- Before the next power of ten the leading digit increases by k
    and no other digit changes. -/
private theorem addPrefix {k m t : Nat} (hk : k<10) (lt : t<(10-k)*10^m) :
    D.s (k*10^m+t)=k+D.s t := by
  have q : t/10^m<10-k := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have split : D.s t=D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
  have f : D.s ((k+t/10^m)*10^m+t%10^m)=D.s (k+t/10^m)+D.s (t%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (t/10^m),Nat.div_add_mod,
    D.small (k+t/10^m) (by change _<10;omega)] at f
  rw [f,split,D.small (t/10^m) (by change _<10;omega),Nat.add_assoc]

/-- Without repeats a nonnegative comparison path can be read
    directly as a run, including its final output at clock P. -/
private theorem noRepeatPath {h d u J i r x j y : Nat} (s : Scene h d u)
    (none : ∀ t, J≤t → t<10^h → ¬RepeatAt h (2+d) u t)
    (hi : J≤i) (p : Run D h (2+d) u i r x)
    (path : Path (2+d) i x j y) (time : j≤10^h) :
    Run D h (2+d) u j r y := by
  induction path with
  | refl => exact p
  | @step t v w k z eq rest ih =>
    have := rest.order
    have lt : t<10^h := by omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p lt).1
    have small : trial D h (2+d) t v<((10^h:Nat):Int) := by
      apply Classical.byContradiction
      intro bad
      exact none t hi lt ⟨r,v,p,by omega⟩
    have next : Run D h (2+d) u (t+1) r w := by
      have rule : trial D h (2+d) t v=(w:Int) := by
        rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
      rw [← rule]
      exact .advance p ok small
    exact ih (by omega) next time

/-- Visit the prescribed clock, recover from a negative state if
    necessary, and follow the translated lower path to the last row. -/
theorem reachHigh {h d u k : Nat} (s : Scene h d u)
    (casesK : (d=2 ∧ k=1) ∨ (d=3 ∧ k=3))
    (sparse : ∀ c u i r w, Clock.Setup D h c u → i+1<10^h →
      Clock.Run D h c u i r w → w<0 → 8*(D.s (i+1)+D.s (i+2)+2)≤9*h →
      (∃ z, Clock.Run D h c u (i+1) r z ∧ 0≤z) ∨
      (∃ z, Clock.Run D h c u (i+2) r z ∧ (9*h:Nat)≤4*z))
    (none : ∀ i, k*10^(h-1)≤i → i<10^h → ¬RepeatAt h (2+d) u i) :
    ∃ i r x, k*10^(h-1)≤i ∧ i≤10^h ∧ (10-k)*10^(h-1)≤x ∧ Clock.Run D h (2+d) u i r (x:Nat) := by
  let J := k*10^(h-1)
  let T := (10-k)*10^(h-1)
  let b := 2+d-k
  have hh := s.height
  have hk : k<10 := by omega
  have hb : 2≤b ∧ b≤5 := by unfold b;omega
  have size : 100≤10^(h-1) := D.pow_mono (by omega : 2≤h-1)
  have big : 100≤T := Nat.le_trans size (Nat.le_mul_of_pos_left _ (by omega))
  have total : J+T=10^h := by
    unfold J T
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : k≤10),← Nat.pow_succ',
      show (h-1).succ=h by omega]
  have digitJ : D.s J=k := by
    have g := addPrefix (m:=h-1) hk (t:=0) (by change 0<T;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    exact g
  have clk (t : Nat) (lt : t<T) : D.s (J+t)=D.s J+D.s t := by
    rw [digitJ];exact addPrefix hk lt
  obtain ⟨r,_,w,p⟩ := visit D s.setup (by omega : J<10^h)
  have ready : ∃ i x : Nat, i≤2 ∧ (i=2 → 10≤x) ∧ Run D h (2+d) u (J+i) r x := by
    by_cases neg : w<0
    · have cheap : 8*(D.s (J+1)+D.s (J+2)+2)≤9*h := by
        rw [clk 1 (by omega),clk 2 (by omega),digitJ,D.small 1 (by decide),D.small 2 (by decide)]
        omega
      rcases sparse _ _ _ _ _ s.setup (by omega) p neg cheap with ⟨z,q,sz⟩|⟨z,q,sz⟩
      · exact ⟨1,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg sz];exact q⟩
      exact ⟨2,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤z)];exact q⟩
    exact ⟨0,w.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤w)];exact p⟩
  obtain ⟨i,x,hi,good,q⟩ := ready
  have ph : allowed b i x=true := by
    have tag := runTag s q (by omega)
    rw [Int.toNat_ofNat] at tag
    have := residue J
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed b
    rw [decide_eq_true_eq];omega
  have div : 100 ∣ T :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤h-1)) _
  obtain ⟨j,y,time,high,path⟩ := alignedLower hb div (by omega) hi ph (fun e => .inr (good e))
  have price : b+D.s J=2+d+D.s 0 := by rw [D.s_zero];unfold b;omega
  obtain ⟨l,z,hz,up,t⟩ := Speed.translate price clk
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) path time high
  rw [Nat.zero_add] at up t
  rw [total] at hz
  have := t.order
  exact ⟨l,r,z,by change J≤l;omega,hz,up,noRepeatPath s none (by change J≤J+i;omega) q t hz⟩

end Classification.Decimal.GateBound

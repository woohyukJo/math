import Classification.Six.Floors
import Classification.Six.Scan

namespace Classification.Six
variable {a b c d n m i j x y r : Nat}

theorem longFloor (kind : Kind a c) (hr : 2≤r) (hn : 2*height r+1≤n) (d : Nat) :
    Bound a c d (6^n) (6^r) (2*6^(height r)) (6^r) :=
  extendPower (by omega) hn (fun t => floors kind (weak kind) r hr (d+t))

theorem late (kind : Kind a b) (cost : c≤b+d+1)
    (hr : 2≤r) (hn : 2*height r+1≤n) (hm : n<m)
    (lo : 6^n≤i) (hi : j≤6^m) (small : x≤6^r) (tag : Tagged a c d i x)
    (path : Track c d i x j y) : y≤2*6^(height r) ∧ (j=6^m → y≤6^r) := by
  have enough : 6≤6^(m-n) := R.pow_mono (by omega : 1≤m-n)
  have g := suffix (a:=a) (c:=c) (d:=d) (B:=0) (q:=1) (n:=n) (m:=m)
    (by omega) (by omega) (by omega) (by intro;omega) (by
      intro v hv _
      have := R.s_pos v hv
      rw [R.s_zero];omega) (longFloor kind hr hn)
  rw [Nat.one_mul] at g
  have := path.time
  have h := g lo (by omega) (by omega) tag path
  exact ⟨by omega,fun e => by have := h.2 (by omega);omega⟩

theorem charge {q : Nat} (lo : 6^m<q) (hi : q<6*6^m) : 2≤R.s q := by
  have div : q/6^m<6 := (Nat.div_lt_iff_lt_mul (R.pow_pos m)).mpr hi
  have split : R.s q=R.s (q/6^m)+R.s (q%6^m) := R.splitDigit q m
  rw [R.small _ div] at split
  have low : 1≤q/6^m := (Nat.le_div_iff_mul_le (show 0<6^m from R.pow_pos m)).mpr
    (by rw [Nat.one_mul];omega)
  by_cases high : 2≤q/6^m
  · omega
  have eq := Nat.div_add_mod q (6^m)
  rw [show q/6^m=1 by omega,Nat.mul_one] at eq
  have := R.s_pos (q%6^m) (by omega);omega

theorem sizes (hn : 18≤n) : ∃ r≥2, 2*height r+1≤n ∧ 5*n+2≤6^r ∧
    9*((5*n+2)*6^(2*height r+1))<6^n ∧ 2*6^(height r)<6^n := by
  by_cases sm : n<40
  · have big : 6^18≤6^n := R.pow_mono hn
    refine ⟨4,by decide,?_⟩
    rw [show height 4=6 by decide];omega
  let t := n/5
  have fit := heightFit t
  have h : 8≤t ∧ 3*t+13≤n-2 ∧ n≤5*t+4 := by unfold t;omega
  have : 300*t+600<6^t := Reverse.growth R _ (by omega)
  have low : 5*n+2≤6^t := by omega
  refine ⟨t,by omega,by omega,low,?_,R.double (by omega : height t<n)⟩
  have b := Nat.mul_le_mul_right (6^(2*height t+1)) low
  rw [← Nat.pow_add] at b
  have : 6^(t+(2*height t+1))≤6^(n-2) := R.pow_mono (by omega : t+(2*height t+1)≤n-2)
  have pos : 0<6^(n-2) := R.pow_pos _
  have e : 6^n=36*6^(n-2) := by
    change _=6^2*6^(n-2)
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2≤n)]
  omega

/-- The gap at the first sixth lasts long enough to reduce the
    coefficient of any later excess to a bounded one. -/
theorem afterGap (kind : Kind a b) (cost : c=b+1)
    (hn : 18≤n) (lo : 6^n≤i) (hi : j≤6^(n+1)) (gap : 9*x≤8*6^n)
    (tag : Tagged a c 0 i x) (path : Track c 0 i x j y) : y<2*6^n := by
  obtain ⟨r,hr,len,low,hold,peakSize⟩ := sizes hn
  let t := 2*height r+1
  let q := 6^(n-t)+1
  have hc : c≤2 := by unfold Kind at kind;omega
  have eq : q*6^t=6^n+6^t := by
    unfold q;rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel len]
  have lg : 6^(n+1-t)=6*6^(n-t) := by
    rw [← Nat.pow_succ',show (n-t).succ=n+1-t by change t≤n at len;omega]
  have pos : 0<6^(n-t) := R.pow_pos _
  have lim : q<6^(n+1-t) := by unfold q;omega
  have g := suffix (a:=a) (B:=6^n) (c:=c) (d:=0) (by unfold t;omega : 1≤t)
    (by change t≤n at len;omega : t≤n+1) lim (by
      intro v hv
      have : R.s v≤5*n := R.lowDigits n v hv
      omega) (by
      intro u hu h
      have := charge (show 6^(n-t)<u from hu) (by omega)
      rw [show R.s (6^n)=1 from R.powSum n];omega)
    (longFloor kind hr (Nat.le_refl t))
  have early (k v : Nat) (p : Track c 0 i x k v) (hk : k≤q*6^t) : v≤6^n := by
    have nz : 0<6^t := R.pow_pos _
    have d := Nat.mul_le_mul (show 5*n+c≤5*n+2 by omega) (show k-i≤6^t by omega)
    change 9*((5*n+2)*6^t)<6^n at hold
    exact Nat.le_of_lt (waitBelow (by omega) p)
  have := peak (by omega) hi tag path early g
  omega

end Classification.Six

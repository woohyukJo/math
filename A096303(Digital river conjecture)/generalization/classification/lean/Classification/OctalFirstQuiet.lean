import Classification.OctalFiveHold
import Classification.OctalNoMiddle

namespace Classification.Octal.GateBound
open Clock Ascend Speed Envelope

variable {h u i r x n v : Nat}

/-- Adding 3Q to a clock below 5Q does not carry into the next digit. -/
theorem fiveClock {m t : Nat} (lt : t<5*8^m) :
    O.s (3*8^m+t)=O.s (3*8^m)+O.s t := by
  have split : O.s t=O.s (t/8^m)+O.s (t%8^m) := O.splitDigit t m
  have q : t/8^m<5 := (Nat.div_lt_iff_lt_mul (O.pow_pos m)).mpr lt
  have low := Nat.mod_lt t (O.pow_pos m)
  have g : O.s (3*8^m+0)=O.s 3+O.s 0 := O.prefixSum _ m _ (O.pow_pos _)
  rw [Nat.add_zero,O.s_zero,Nat.add_zero,O.small 3 (by decide)] at g
  have f : O.s ((3+t/8^m)*8^m+t%8^m)=O.s (3+t/8^m)+O.s (t%8^m) :=
    O.prefixSum _ m _ low
  have id : (3+t/8^m)*8^m+t%8^m=3*8^m+t := by
    rw [Nat.add_mul,Nat.mul_comm (t/8^m),Nat.add_assoc,Nat.div_add_mod]
  rw [id,O.small (3+t/8^m) (by change _<8;omega)] at f
  rw [split,f,O.small (t/8^m) (by change _<8;omega),g,Nat.add_assoc]

theorem firstStart (s : Scene h 1 3 u) (sparse : Sparse h) :
    ∃ t r x, t≤2 ∧ (t=2 → 10≤x) ∧ Run O h 4 u (3*8^(h-1)+t) r (x:Nat) := by
  let Q := 8^(h-1)
  have hh := s.height
  have big : 64≤Q := O.pow_mono (by omega : 2≤h-1)
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  obtain ⟨r,_,w,p⟩ := visit O s.setup (show 3*Q<O.b^h by change 3*Q<8^h;omega)
  by_cases good : 0≤w
  · exact ⟨0,r,w.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg good];exact p⟩
  have digits (t : Nat) (ht : t≤2) : O.s (3*Q+t)=3+t := by
    rw [show O.s (3*Q+t)=O.s 3+O.s t from
          O.prefixSum 3 (h-1) t (by change t<Q;omega),
        O.small 3 (by decide),O.small t (by change _<8;omega)]
  have cost : 8*(O.s (3*Q+1)+O.s (3*Q+2)+2)≤7*h := by
    rw [digits 1 (by decide),digits 2 (by decide)];omega
  rcases sparse _ _ _ _ _ s.setup (by omega) p (by omega) cost with ⟨z,b,l⟩|⟨z,b,l⟩
  · exact ⟨1,r,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg l];exact b⟩
  exact ⟨2,r,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤z)];exact b⟩

theorem reachFive (s : Scene h 1 3 u) (lo : i≤2) (start : i=2 → 10≤x)
    (p : Run O h 4 u (3*8^(h-1)+i) r x) :
    ∃ j y, j≤8^h ∧ 5*8^(h-1)≤y ∧ Path 4 (3*8^(h-1)+i) x j y := by
  let Q := 8^(h-1)
  have hh := s.height
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have base : Case 1 1 := ⟨.inl rfl,.inl rfl⟩
  have ph := runTag s p (by omega)
  rw [Int.toNat_ofNat] at ph
  have tag : Tagged 1 1 0 i x := by
    have g : Envelope.phase 4 0 (3*Q+i) x=Envelope.phase 1 0 i x := by
      have : Q%7=1 := power _
      unfold Envelope.phase;omega
    unfold Tagged
    rw [← g];exact ph
  have div : 64 ∣ 5*Q := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 8 (by omega : 2≤h-1)) 5
  have pos : 0<Q := O.pow_pos _
  obtain ⟨j,y,lim,high,path⟩ := alignedLower base div (by omega) lo
    ((Ascend.label base).mpr tag) (fun t => .inr (start t))
  have d : O.s (3*Q+0)=O.s 3+O.s 0 := O.prefixSum _ (h-1) _ pos
  rw [Nat.add_zero,O.s_zero,Nat.add_zero,O.small 3 (by decide)] at d
  have eq : 1+O.s (3*Q)=4+O.s 0 := by rw [d,O.s_zero]
  obtain ⟨t,z,ht,hz,b⟩ := Speed.translate eq (fun _ => fiveClock (m:=h-1))
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim high
  rw [Nat.zero_add] at hz b
  exact ⟨t,z,by change t≤3*Q+5*Q at ht;omega,hz,b⟩

/-- For the physical label 3,6,5, excluding a short interval of
    repeats in the first block suffices for the second entry bound. -/
theorem firstQuietTransfer (s : Scene h 1 3 u) (hh : 65≤h) (sparse : Sparse h)
    (bound : Tight (h-1))
    (quiet : ∀ i, 3*8^(h-1)≤i → i<late h 3 → ¬RepeatAt h 4 u i)
    (hit : Passes O h 4 u n v) :
    v≤3*8^(h-1)+14*h ∨ 8^h≤v+8^(h/2) := by
  by_cases later : ∃ k, late h 3≤k ∧ k<8^h ∧ RepeatAt h 4 u k
  · obtain ⟨k,l,b,g⟩ := later
    have := lateRepeat s g l b hit
    unfold Near at this
    have : 0<8^(h-1) := O.pow_pos _
    omega
  have none (k : Nat) (lo : 3*8^(h-1)≤k) (hi : k<8^h) : ¬RepeatAt h 4 u k := by
    by_cases early : k<late h 3
    · exact quiet k lo early
    exact fun g => later ⟨k,by omega,hi,g⟩
  obtain ⟨i,r,x,lo,start,p⟩ := firstStart s sparse
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : 64≤8^(h-1) := O.pow_mono (by omega : 2≤h-1)
  have small : trial O h 4 (3*8^(h-1)+i) x<((8^h:Nat):Int) := by
    by_cases g : trial O h 4 (3*8^(h-1)+i) x<((8^h:Nat):Int)
    · exact g
    exact False.elim (none _ (by omega) (by omega) ⟨r,x,p,by omega⟩)
  obtain ⟨j,y,lim,high,run⟩ := reachFive s lo start p
  have e : h-1+1=h := by omega
  obtain ⟨z,t,q⟩ := FiveHold.hold (by omega : 64≤h-1) bound (by rw [e];exact lim) high
  rw [e] at q t
  have finish := readEnd s.setup p hit (run.trans q) rfl (by omega) small
    (fun k g => none k (by omega))
  exact .inl (by omega)

end Classification.Octal.GateBound

import Classification.OctalTimingHold

namespace Classification.Octal.Timing
open GateBound Ascend Clock Envelope

variable {h u i r x : Nat}

def cut (h : Nat) := 8^(h-1)+2*8^(h-2)

theorem cutEq (hh : 2≤h) : cut h=10*8^(h-2) := by
  rw [cut,show 8^(h-1)=8*8^(h-2) by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]]
  omega

theorem cutDigits (hh : 2≤h) {t : Nat} (lt : t<6*8^(h-2)) :
    O.s (cut h+t)=3+O.s t := by
  rw [cutEq hh,Early.prefixRoom (p:=10) (m:=h-2) (t:=t) lt,
      digEq 10 (by decide),show dig 10=3 by decide]

theorem start (s : Scene h 2 3 u) (sparse : Sparse h) :
    ∃ t r x, t≤2 ∧ (t=2 → 10≤x) ∧ Run O h 5 u (cut h+t) r (x:Nat) := by
  have hh := s.height
  have big : 64≤8^(h-2) := O.pow_mono (by omega : 2≤h-2)
  have pow : 8^h=64*8^(h-2) := by
    rw [show (64:Nat)=8^2 by decide,← Nat.pow_add,show 2+(h-2)=h by omega]
  have e := cutEq (by omega : 2≤h)
  obtain ⟨r,_,w,p⟩ := visit O s.setup (show cut h<O.b^h by change cut h<8^h;omega)
  by_cases good : 0≤w
  · exact ⟨0,r,w.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg good];exact p⟩
  have digits (t : Nat) (ht : t≤2) : O.s (cut h+t)=3+t := by
    rw [cutDigits (by omega) (by omega),O.small t (by change _<8;omega)]
  have cost : 8*(O.s (cut h+1)+O.s (cut h+2)+2)≤7*h := by
    rw [digits 1 (by decide),digits 2 (by decide)];omega
  rcases sparse _ _ _ _ _ s.setup (by omega) p (by omega) cost with ⟨z,b,l⟩|⟨z,b,l⟩
  · exact ⟨1,r,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg l];exact b⟩
  exact ⟨2,r,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤z)];exact b⟩

theorem reach (hh : 80≤h) (s : Scene h 2 3 u) (lo : i≤2) (initial : i=2 → 10≤x)
    (p : Run O h 5 u (cut h+i) r x) :
    ∃ y, 5*8^(h-2)≤y ∧ Path 5 (cut h+i) x (2*8^(h-1)) y := by
  have base : Case 2 2 := ⟨.inr rfl,.inl rfl⟩
  have ph := runTag s p (by omega)
  rw [Int.toNat_ofNat] at ph
  have e := cutEq (by omega : 2≤h)
  have tag : Tagged 2 2 0 i x := by
    have g : Envelope.phase 5 0 (cut h+i) x=Envelope.phase 2 0 i x := by
      have : 8^(h-2)%7=1 := power _
      unfold Envelope.phase;omega
    unfold Tagged
    rw [← g];exact ph
  have div : 64 ∣ 6*8^(h-2) := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 8 (by omega : 2≤h-2)) 6
  have pos : 0<8^(h-2) := O.pow_pos _
  obtain ⟨j,y,lim,high,path⟩ := alignedLower base div (by omega) lo
    ((Ascend.label base).mpr tag) (fun t => .inr (initial t))
  have d : O.s (cut h)=3 := by
    have := cutDigits (by omega : 2≤h) (t:=0) (by omega)
    simpa only [Nat.add_zero,O.s_zero] using this
  have eq : 2+O.s (cut h)=5+O.s 0 := by rw [d,O.s_zero]
  obtain ⟨t,z,ht,hz,b⟩ := Speed.translate eq
    (fun t lt => by rw [d];exact cutDigits (by omega) lt)
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim high
  rw [Nat.zero_add] at hz b
  have := b.order
  obtain ⟨v,top,tail⟩ := hold (m:=h-2) (p:=16) (q:=6) (i:=t) (by omega)
    (by decide) (by omega) (by omega) hz
  rw [show 2*8^(h-1)=16*8^(h-2) by
    rw [show 8^(h-1)=8*8^(h-2) by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]]
    omega]
  exact ⟨v,top,b.trans tail⟩

end Classification.Octal.Timing

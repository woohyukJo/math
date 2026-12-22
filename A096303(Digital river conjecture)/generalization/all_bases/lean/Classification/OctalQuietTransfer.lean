import Classification.OctalQuiet
namespace Classification.Octal.GateBound
open Clock Ascend Speed Envelope

def Tight (m : Nat) := ∃ V S f, Control m V S f ∧ V≤14*m

theorem tight : ∃ L, ∀ m≥L, Tight m := by
  obtain ⟨L,g⟩ := Reverse.sharp O 0 0
  refine ⟨L+40,?_⟩
  intro m h
  obtain ⟨E,le,b⟩ := g (7*m) (by omega)
  change 1*E≤7*m at le
  have rev : O.Rev (-1) (7*m) (7*m+E) false := O.revMono b (by omega) (by omega) (by omega)
  have lim : 300*m+600<8^m := Reverse.growth O m (by omega)
  obtain ⟨f,t⟩ := ceilingOfRev (8^m) rev
  refine ⟨_,m,f,⟨t,by omega,?_,by omega,by omega,by omega,fun _ => ceilingOfRev _ rev⟩,by omega⟩
  intro r hr
  have : 8*O.s r≤7*m := Clock.smallDigits O m r (by omega) (by change r≤2*(7*m);omega)
  omega

variable {h a u i r n x v : Nat}

theorem sevenClock {m t : Nat} (lt : t<7*8^m) :
    O.s (8^m+t)=O.s (8^m)+O.s t := by
  have split : O.s t=O.s (t/8^m)+O.s (t%8^m) := O.splitDigit t m
  have q : t/8^m<7 := (Nat.div_lt_iff_lt_mul (O.pow_pos m)).mpr lt
  have low := Nat.mod_lt t (O.pow_pos m)
  have f : O.s ((t/8^m+1)*8^m+t%8^m)=O.s (t/8^m+1)+O.s (t%8^m) :=
    O.prefixSum _ m _ low
  have id : (t/8^m+1)*8^m+t%8^m=8^m+t := by
    rw [Nat.succ_mul,Nat.mul_comm (t/8^m),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
  rw [id,O.small (t/8^m+1) (by change _<8;omega)] at f
  rw [split,f,O.small (t/8^m) (by change _<8;omega),show O.s (8^m)=1 from O.powSum m]
  omega

theorem reachSeven (s : Scene h a 2 u) (lo : i≤2)
    (p : Run O h (a+2) u (8^(h-1)+i) r x) :
    ∃ j y, j≤8^h ∧ 7*8^(h-1)≤y ∧ Path (a+2) (8^(h-1)+i) x j y := by
  let Q := 8^(h-1)
  have hh := s.height
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have base : Case a (a+1) := ⟨s.cycle,.inr rfl⟩
  have ph := runTag s p (by omega)
  rw [Int.toNat_ofNat] at ph
  have tag : Tagged a (a+1) 0 i x := by
    have g : Envelope.phase (a+2) 0 (Q+i) x=Envelope.phase (a+1) 0 i x := by
      have : Q%7=1 := power _
      unfold Envelope.phase;omega
    unfold Tagged
    rw [← g];exact ph
  have div : 64 ∣ 7*Q := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 8 (by omega : 2≤h-1)) 7
  have pos : 0<Q := O.pow_pos _
  obtain ⟨j,y,lim,high,path⟩ := alignedLower base div (by omega) lo
    ((Ascend.label base).mpr tag) (fun _ => .inl rfl)
  have eq : (a+1)+O.s Q=(a+2)+O.s 0 := by rw [show O.s Q=1 from O.powSum _,O.s_zero]
  obtain ⟨t,z,ht,hz,b⟩ := Speed.translate eq (fun _ => sevenClock (m:=h-1))
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim high
  rw [Nat.zero_add] at hz b
  exact ⟨t,z,by change t≤Q+7*Q at ht;omega,hz,b⟩

/-- No assumption on the first two possible repeat indices at Q.
    The common forbidden interval starts at Q+2. -/
theorem quietTransfer (s : Scene h a 2 u) (sparse : Sparse h) (bound : Tight (h-1))
    (quiet : Quiet h a u) (hit : Passes O h (a+2) u n v) : InGate h v := by
  by_cases later : ∃ k, late h 2≤k ∧ k<8^h ∧ RepeatAt h (a+2) u k
  · obtain ⟨k,l,b,g⟩ := later
    have := lateRepeat s g l b hit
    unfold Near at this
    have : 0<8^(h-1) := O.pow_pos _
    unfold InGate;omega
  obtain ⟨i,r,x,lo,p,small,none⟩ := chooseStart s sparse quiet
    (fun k l b g => later ⟨k,l,b,g⟩)
  obtain ⟨j,y,lim,high,run⟩ := reachSeven s lo p
  obtain ⟨V,S,f,ctl,low⟩ := bound
  have hh := s.height
  have e : h-1+1=h := by omega
  obtain ⟨z,t,q⟩ := Restart.hold (by omega : 3≤h-1) (by omega : 1≤a+1)
    ctl (by rw [e];exact lim) high
  rw [e] at q
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : 64≤8^(h-1) := O.pow_mono (by omega : 2≤h-1)
  have finish := readEnd s.setup p hit (run.trans q) rfl (by omega) small none
  exact .inl (by omega)

end Classification.Octal.GateBound

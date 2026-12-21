import Classification.OctalReset
namespace Classification.Octal.GateBound
open Clock Envelope

variable {h a d u i j r x y n v : Nat}

/-- Stop the ordinary comparison at its first high output. This
    supplies both a repeat and the prefix to which delay applies. -/
theorem truncate (s : Scene h a d u) (run : Run O h (a+d) u i r x)
    (path : Ascend.Path (a+d) i x j y) (hi : j≤8^h) (top : 8^h≤y) :
    ∃ k z, k<j ∧ 8^h≤z ∧ Ascend.Path (a+d) i x (k+1) z ∧
      RepeatAt h (a+d) u k := by
  induction path with
  | refl i x =>
    have g : (x:Int)<((8^h:Nat):Int) := runHigh O (fits O s.setup) run
    omega
  | @step t b w k z eq rest ih =>
    have lt := rest.order
    have small : t<8^h := by omega
    have rule : trial O h (a+d) t b=(w:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    by_cases hit : 8^h≤w
    · exact ⟨t,w,by omega,hit,.step eq (.refl _ _),r,b,run,by rw [rule];omega⟩
    have ok := (safe O s.setup.large (fits O s.setup) s.setup.init run small).1
    have next : Run O h (a+d) u (t+1) r w := by
      rw [← rule]
      exact .advance run ok (by change _<((8^h:Nat):Int);rw [rule];omega)
    obtain ⟨m,v,lim,big,p,rep⟩ := ih next hi top
    exact ⟨m,v,lim,big,.step eq p,rep⟩

theorem fromEarly (s : Scene h a 1 u) (run : Run O h (a+1) u i r x) (clock : i≤2) :
    ∃ k z, k<8^h ∧ 8^h≤z ∧ Track (a+1) 0 i x (k+1) z ∧ RepeatAt h (a+1) u k := by
  have base : Ascend.Case a (a+1) := ⟨s.cycle,.inr rfl⟩
  have ph : Ascend.allowed a (a+1) i x=true := by
    rw [Ascend.label base]
    have g := runTag s run (by omega)
    rw [Int.toNat_ofNat] at g
    exact g
  have hh := s.height
  have div : 64 ∣ 8^h := Nat.pow_dvd_pow 8 (by omega : 2≤h)
  obtain ⟨j,y,hi,big,p⟩ := Ascend.alignedLower base div (O.pow_pos _) clock ph
    (fun _ => .inl rfl)
  obtain ⟨k,z,t,top,q,r⟩ := truncate s run p hi big
  exact ⟨k,z,by omega,top,fromPath q,r⟩

/-- The signed initial value has a nonnegative successor by row two.
    If a right-hand tolerance M is available it also controls the height. -/
theorem start (s : Scene h a d u) :
    ∃ i x, i≤2 ∧ (x≤7*h+5 ∨ x+1+u=8^h) ∧ Run O h (a+d) u i 0 x := by
  let w : Int := (8^h:Nat)-1-(u:Int)
  have p : Run O h (a+d) u 0 0 w := .init
  by_cases good : 0≤w
  · refine ⟨0,w.toNat,by decide,.inr (by unfold w at *;omega),?_⟩
    rw [Int.toNat_of_nonneg good];exact p
  have hh := s.height
  have large : 8^2≤8^h := O.pow_mono (by omega : 2≤h)
  have coeff : a+d≤5 := by have := s.cycle;have := s.stage;omega
  have cap : u≤8^h+7*h := s.input.1
  have sm : 8*O.s (-1-w).toNat≤7*h :=
    smallDigits O h _ (by omega) (by change _≤2*(7*h);unfold w;omega)
  let z := trial O h (a+d) 0 w
  have eq : z=w+(7*h:Nat)+(a+d:Nat)-O.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg good,show O.s (0+1)=1 from O.small 1 O.nontriv]
    rfl
  have rz : Run O h (a+d) u 1 0 z :=
    negAdvance O s.setup (by change 0<8^h;omega) p (by omega)
  by_cases pos : 0≤z
  · refine ⟨1,z.toNat,by decide,.inl (by omega),?_⟩
    rw [Int.toNat_of_nonneg pos];exact rz
  have low : -(7*h:Nat)-1≤w := by unfold w;omega
  have b : 8*O.s (-1-z).toNat≤7*h :=
    smallDigits O h _ (by omega) (by change _≤2*(7*h);omega)
  let y := trial O h (a+d) 1 z
  have e : y=z+(7*h:Nat)+(a+d:Nat)-O.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg pos,show O.s (1+1)=2 from O.small 2 (by decide)]
    rfl
  refine ⟨2,y.toNat,by decide,.inl (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact negAdvance O s.setup (by change 1<8^h;omega) rz (by omega)

theorem hasRepeat (s : Scene h a 1 u) : ∃ i<8^h, RepeatAt h (a+1) u i := by
  obtain ⟨i,x,t,_,run⟩ := start s
  obtain ⟨k,_,hi,_,_,rep⟩ := fromEarly s run t
  exact ⟨k,hi,rep⟩

def GateDelay (a h : Nat) := Delay a (a+1) 0 (8^(h/2)) (8^h) (late h 1)

theorem fromRight (s : Scene h a 1 u) (wait : GateDelay a h)
    (right : 8^h≤u+8^(h/2)) (hit : Passes O h (a+1) u n v) :
    Near h (8^(h/2)) v := by
  obtain ⟨i,x,t,hx,run⟩ := start s
  have small : x≤8^(h/2) := by have := (size h s.height).2.2.2.1;omega
  obtain ⟨k,z,hi,top,path,rep⟩ := fromEarly s run t
  have tag := runTag s run (by omega)
  rw [Int.toNat_ofNat] at tag
  apply lateRepeat s rep _ hi hit
  by_cases early : k<late h 1
  · have := wait early small tag path;omega
  omega

end Classification.Octal.GateBound

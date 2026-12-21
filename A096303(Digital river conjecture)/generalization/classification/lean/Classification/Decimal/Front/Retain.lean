import Classification.Decimal.Gate.Wide

namespace Classification.Decimal.GateBound
open Clock

/-- As long as the clock does not repeat, a high position stays within
    11h of any attained threshold J for which the complementary prefix
    has digit sum at most 17. -/
theorem retainFixed : ∃ L, ∀ h≥L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h≤J → J≤10^h → D.s (10^h-J)≤17 →
    i≤j → j≤10^h → J≤x → Run D h (2+d) u i r (x:Nat) →
    (∀ t z, i≤t → t<j → Run D h (2+d) u t r z →
      trial D h (2+d) t z<((10^h:Nat):Int)) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J≤y+11*h := by
  obtain ⟨T,sharp⟩ := Reverse.sharp D 17 1
  refine ⟨T+64,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨E,lim,rev⟩ := sharp (9*h) (by omega)
  change 10*E≤9*h at lim
  obtain ⟨f,b⟩ := rev 17 (by decide)
  suffices g : ∀ t, i≤t → t≤j → ∃ z : Nat, Run D h (2+d) u t r (z:Nat) ∧
      J≤z+1+f (10^h-t) by
    obtain ⟨y,path,bound⟩ := g j order (Nat.le_refl _)
    have := (b (10^h-j)).2.1
    exact ⟨y,path,by omega⟩
  intro t
  induction t with
  | zero =>
    intro lo _
    have e : i=0 := by omega
    rw [e] at p
    exact ⟨x,p,by omega⟩
  | succ t ih =>
    intro lo hi
    by_cases e : i=t+1
    · rw [e] at p
      exact ⟨x,p,by omega⟩
    obtain ⟨z,path,low⟩ := ih (by omega) (by omega)
    let n := 10^h-(t+1)
    have clock : D.s t+D.s n=9*h := by
      have w : D.s (10^h-1-n)+D.s n=9*h :=
        D.complement h n (by change n<10^h;unfold n;omega)
      rw [show 10^h-1-n=t by unfold n;omega] at w
      exact w
    rw [show 10^h-t=n+1 by unfold n;omega] at low
    have fit : z<10^h := by
      have w : (z:Int)<((10^h:Nat):Int) := runHigh D (fits D s.setup) path
      omega
    have keep : J+D.s t≤z+D.s z+(2+d)+1+f n := by
      by_cases reached : J≤z
      · have := (b n).1;omega
      let a := J-1-z
      have le : a≤f (n+1) := by unfold a;omega
      have next := (b n).2.2 a le (by intro bad;cases bad)
      unfold ZeroCycle.Short.Radix.F at next
      have comp : D.s (10^h-1-z)+D.s z=9*h := D.complement h z fit
      rw [show 10^h-1-z=10^h-J+a by unfold a;omega] at comp
      have := D.subadd (10^h-J) a
      unfold a at *;omega
    have fn := (b n).2.1
    let y := z+D.s z+(2+d)-D.s t
    have out : trial D h (2+d) t z=(y:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat]
      unfold y;omega
    have small : trial D h (2+d) t z<((10^h:Nat):Int) := quiet t z (by omega) hi path
    refine ⟨y,?_,by change J≤y+1+f n;unfold y;omega⟩
    rw [← out]
    exact .advance path (by change -((10^h:Nat):Int)≤(z:Int) ∧ (z:Int)<((10^h:Nat):Int);omega) small

/-- A large value on the extra clock P must have come from an
    ordinary advance at P−1. Its distance reads the actual output. -/
private theorem endValue {h d u i r n v : Nat} {w : Int} (s : Scene h d u)
    (last : i=10^h) (high : ((9*h+5:Nat):Int)≤w)
    (p : Run D h (2+d) u i r w) (pass : Passes D h (2+d) u n v) :
    (v:Int)+1+w=((10^h:Nat):Int) := by
  have coeff : 2+d≤5 := by have := s.stage;omega
  cases p with
  | init => have : 0<10^h := D.pow_pos _;omega
  | repeatRow _ ok big =>
    have small := (repeatSmall D (fits D s.setup) ok big).2.2.1
    change _<((9*h+(2+d):Nat):Int) at small
    omega
  | @advance t r z past _ small =>
    rw [identify D s.setup last past small pass]
    have good : 0≤z := by
      by_cases neg : z<0
      · rw [trial,if_neg (by omega : ¬0≤z)] at high
        change _≤z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-D.s (t+1) at high
        omega
      omega
    have cost : D.s t=9*h := by
      have g : D.s (10^h-1-0)+D.s 0=9*h := D.complement h 0 (D.pow_pos _)
      rw [show 10^h-1-0=t by omega,D.s_zero,Nat.add_zero] at g
      exact g
    change trial D h (2+d) t z<((10^h:Nat):Int) at small
    rw [output,if_neg (by omega : ¬z<0)]
    rw [trial,if_pos good,cost] at small ⊢
    change ((((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat:Int)+1+_ = _
    omega

theorem retainTo : ∃ L, ∀ h≥L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h≤J → J≤10^h → D.s (10^h-J)≤17 →
    i≤j → j≤10^h → J≤x → Run D h (2+d) u i r (x:Nat) →
    (∀ t, i≤t → t<j → ¬ RepeatAt h (2+d) u t) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J≤y+81*h := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨y,q,lim⟩ := keep h hh s large size digits order time high p (fun t z lo hi run => by
    by_cases a : (10^h:Nat)≤trial D h (2+d) t z
    · exact False.elim (quiet t lo hi ⟨r,z,run,a⟩)
    omega)
  exact ⟨y,q,by omega⟩

theorem retainHigh : ∃ L, ∀ h≥L, ∀ {d u k i r x n v : Nat},
    Scene h d u → ((d=2 ∧ k=1) ∨ (d=3 ∧ k=3)) → i≤10^h →
    (10-k)*10^(h-1)≤x → Run D h (2+d) u i r (x:Nat) →
    (∀ j, i≤j → j<10^h → ¬ RepeatAt h (2+d) u j) →
    Passes D h (2+d) u n v → v≤k*10^(h-1)+81*h := by
  obtain ⟨L,keep⟩ := retainTo
  refine ⟨L,?_⟩
  intro h hl d u k i r x n v s choice time high p quiet pass
  have hh := s.height
  let Q := 10^(h-1)
  let J := (10-k)*Q
  have pow : 10^h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have grow : 300*(h-1)+600<Q := Reverse.growth D _ (by omega)
  have a : 7*Q≤J := Nat.mul_le_mul_right Q (by omega)
  have b : J+k*Q=10^h := by
    unfold J
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : k≤10),pow]
  have digits : D.s (10^h-J)≤17 := by
    have g : D.s (k*Q+0)=D.s k+D.s 0 := D.prefixSum k (h-1) 0 (D.pow_pos _)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero,D.small k (by change k<10;omega)] at g
    rw [show 10^h-J=k*Q by omega,g]
    omega
  obtain ⟨y,path,low⟩ := keep h hl s (by omega) (by omega) digits time (Nat.le_refl _)
    high p quiet
  have last := endValue s rfl (by omega) path pass
  change v≤k*Q+81*h
  omega

theorem retainMiddle : ∃ L, ∀ h≥L, ∀ {d u i r x j : Nat},
    Scene h d u → i≤j → j≤10^h → 10^(h-1)+10^(h-2)≤x →
    Run D h (2+d) u i r (x:Nat) →
    (∀ t, i≤t → t<j → ¬ RepeatAt h (2+d) u t) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ 10^(h-1)+10^(h-2)≤y+81*h := by
  obtain ⟨L,keep⟩ := retainTo
  refine ⟨L,?_⟩
  intro h hl d u i r x j s order time high p quiet
  have hh := s.height
  have a : 10^(h-1)=10*10^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have b : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have grow : 300*(h-2)+600<10^(h-2) := Reverse.growth D _ (by omega)
  apply keep h hl s (by omega) (by omega) _ order time high p quiet
  have g : D.s (89*10^(h-2)+0)=D.s 89+D.s 0 := D.prefixSum 89 (h-2) 0 (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,digEq 89 (by decide)] at g
  rw [show 10^h-(10^(h-1)+10^(h-2))=89*10^(h-2) by omega,g]
  decide

end Classification.Decimal.GateBound

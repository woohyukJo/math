import Nonary.Envelope0
import Nonary.Envelope1
import Nonary.Pivot
namespace Nonary

def Covers (H U b c a n : Nat) :=
  ∃ f : Nat → Nat → Prop,
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, x ≤ H → f i x) ∧
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, f i x → x ≤ U) ∧
    (∀ x, f (a+n) x → x ≤ H) ∧
    ∀ i, a ≤ i → i < a+n → ∀ x, f i x →
      f (i+1) (F x+b-(s i+c))

def Orbit (H U b c a : Nat) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧
    ∀ x, f i x → f (i+1) (F x+b-(s i+c))

def Fwd (H U : Nat) := ∀ c, Orbit H U 0 c 0
def Cycle (H U N : Nat) := ∀ c, Covers H U 0 c 0 N
def Late (H U a : Nat) := Orbit H U 1 0 a

theorem cycleOrbit {H U p : Nat} (cy : Cycle H U (9^p)) (b c a : Nat)
    (ha : ∀ i, a ≤ i → b ≤ s (i/9^p)) : Orbit H U b c a := by
  let N := 9^p
  let f (i : Nat) := Classical.choose (cy (c+s (i/N)-b))
  have spec (i : Nat) := Classical.choose_spec (cy (c+s (i/N)-b))
  have np : 0<N := Nat.pow_pos (by decide)
  refine ⟨fun i => f i (i%N),?_⟩
  intro i hi
  have h := spec i
  have m := Nat.mod_lt i np
  refine ⟨h.1 (i%N) (by omega) (by omega),h.2.1 (i%N) (by omega) (by omega),?_⟩
  intro x hx
  have l := h.2.2.2 (i%N) (by omega) (by omega) x hx
  have e := s_prefix (i/N) p (i%N) m
  change s (i/N*N+i%N)=s (i/N)+s (i%N) at e
  rw [Nat.mul_comm,Nat.div_add_mod] at e
  have hcost := ha i hi
  change b ≤ s (i/N) at hcost
  rw [show F x+0-(s (i%N)+(c+s (i/N)-b))=F x+b-(s i+c) by omega] at l
  by_cases last : i%N+1=N
  · rw [last] at l
    have endpt : ∀ x, f i (0+N) x → x ≤ H := h.2.2.1
    rw [Nat.zero_add] at endpt
    have := endpt _ l
    exact (spec (i+1)).1 ((i+1)%N) (by omega)
      (Nat.le_of_lt (by rw [Nat.zero_add]; exact Nat.mod_lt _ np)) _ this
  have d : (i+1)/N=i/N := by
    have e1 := Nat.div_add_mod i N

    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le np).mpr (by rw [Nat.mul_comm]; omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul np).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have r : (i+1)%N=i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  dsimp only [f]
  rw [d,r]
  exact l

theorem lateCycle {H U p : Nat} (cy : Cycle H U (9^p)) (c : Nat) : Orbit H U 1 c (9^p) := by
  apply cycleOrbit cy
  intro i hi
  exact s_pos _ ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa using hi))

theorem succDigit (x : Nat) : s (x+1) ≤ s x + 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [s_eq (x+1),s_eq x]
    by_cases h : x%9=8
    · rw [show (x+1)/9=x/9+1 by omega]
      have := ih (x/9) (by omega)
      omega
    rw [show (x+1)/9=x/9 by omega]
    omega

theorem addDigit (x c : Nat) : s (x+c) ≤ s x+c := by
  induction c with
  | zero => simp
  | succ c ih => rw [← Nat.add_assoc];have := succDigit (x+c);omega

theorem smallDigit {x : Nat} (h : x≤270) : s x ≤ 18 := by
  have b := s_prefix (x/81) 2 (x%81) (by change x%81<81;omega)
  rw [show 9^2=81 by decide,show x/81*81+x%81=x by omega,small (x/81) (by omega)] at b
  have c := s_le_of_lt_pow 2 (x%81) (by change _<81;omega)
  by_cases q : x/81 ≤ 2
  · omega
  have d := s_eq (x%81)
  rw [small (x%81/9) (by omega)] at d
  omega

theorem diff (x : Nat) : ∃ a : Int, (s x : Int) - x = 8*a :=
  ⟨(s x : Int)/8-(x:Int)/8,by have := digitMod x;omega⟩

def allowed (B c i x : Nat) :=
  x ≤ 192 ∨ (x ≤ 210 ∧ ∃ a : Int, (x:Int)-(i+1+c:Nat)=2*a) ∨
    (x ≤ 228 ∧ ∃ a : Int, (x:Int)-(i+1+c:Nat)=4*a) ∨
    (x ≤ B+c ∧ ∃ a : Int, (x:Int)-(i+1+c:Nat)=8*a)

theorem forwardStep {i c x a b : Nat} (ha : 246 ≤ a) (hb : 246 ≤ b) (hcost : c≤18) (hu : a ≤ 819)
    (check : stepCheck 0 i a b=true) (h : allowed a c i x) :
    allowed b c (i+1) (F x-(s i+c)) := by
  obtain ⟨p,hp⟩ := diff x
  obtain ⟨q,hq⟩ := diff i
  by_cases cut : s i+c ≤ F x
  · rcases h with low | ⟨u,r,e⟩ | ⟨u,r,e⟩ | ⟨u,r,e⟩
    · have := smallDigit (x:=x) (by omega)
      refine .inr (.inl ⟨?_,(x:Int)-(i+1+c:Nat)+4*(p-q),?_⟩)
      all_goals unfold F at *;omega
    · have := smallDigit (x:=x) (by omega)
      refine .inr (.inr (.inl ⟨?_,r+2*(p-q),?_⟩))
      all_goals unfold F at *;omega
    · have := smallDigit (x:=x) (by omega)
      refine .inr (.inr (.inr ⟨?_,r+p-q,?_⟩))
      all_goals unfold F at *;omega
    by_cases sm : x<c
    · have := smallDigit (x:=x) (by omega)
      apply Or.inl
      unfold F
      omega
    have m : (x-c)%8=(i+1-0)%8 := by
      have z : ((x-c : Nat):Int) = ((i+1:Nat):Int)+8*r := by omega
      have t := Int.add_mul_emod_self_left ((i+1:Nat):Int) 8 r
      rw [← z] at t
      omega
    have d := stepCheck_ok (by decide : 0 ≤ 1) (by omega) hu check (x-c) (by omega) m
    have l := addDigit (x-c) c
    rw [show x-c+c=x by omega] at l
    refine .inr (.inr (.inr ⟨?_,2*r+p-q,?_⟩))
    all_goals unfold F at *;omega
  exact .inl (by omega)
end Nonary

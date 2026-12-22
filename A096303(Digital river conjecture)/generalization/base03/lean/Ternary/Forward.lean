import Ternary.Special
namespace Ternary

def Fwd (H U : Nat) := ∃ f : Nat → Nat, ∀ i, H ≤ f i ∧ f i ≤ U ∧
    ∀ x ≤ f i, F x ≤ f (i+1) + s i

def Cycle (H U N : Nat) := ∃ f : Nat → Nat, f N ≤ H ∧ ∀ i < N, H ≤ f i ∧ f i ≤ U ∧
    ∀ x ≤ f i, F x ≤ f (i+1) + s i

/-- The high-cost suffix permits a decreasing cap on the last U inputs. -/
theorem closeCycle {H u j : Nat} (h : Fwd H (3^u)) (hj : 2*u+2 ≤ j) :
    Cycle H (3^u) (3^j) := by
  obtain ⟨f,hf⟩ := h
  let N := 3^j
  let g := fun i => min (f i) (H+(N-i))
  refine ⟨g,by unfold g N; omega,?_⟩
  intro i hi
  have a := hf i
  unfold g
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  have b := a.2.2 x (by omega)
  by_cases he : f (i+1) ≤ H+(N-(i+1))
  · omega
  have d := (hf (i+1)).2.1
  have c := s_compl j i hi
  have l := s_le_of_lt_pow u (3^j-1-i) (by unfold N at he; omega)
  have r := s_le_of_lt_pow (u+1) x (by rw [Nat.pow_succ]; have := grows u; omega)
  unfold F at *
  omega

theorem liftFwd (p a j H Q : Nat) (ha : 3^p+2*a*3^j < 3^a)
    (hh : 2*a ≤ H) (hq : Q < 3^a) (hu : a+1 ≤ 3*p)
    (h : Cycle H Q (3^j)) : Fwd (3^p) (3^(3*p)) := by
  obtain ⟨f,hend,hf⟩ := h
  let D := 3^a
  let N := 3^j
  let g := fun i => if i < N then 3^p+2*a*i else D+f (i%N)
  have hn : 0 < N := Nat.pow_pos (by decide)
  have hbig : 3^(a+1) ≤ 3^(3*p) := Nat.pow_le_pow_right (by decide) hu
  rw [Nat.pow_succ] at hbig
  change 3^p + 2*a*N < D at ha
  refine ⟨g,fun i => ?_⟩
  have m := Nat.mod_lt i hn
  have b := hf (i%N) m
  by_cases hi : i < N
  · have t := Nat.mul_le_mul_left (2*a) hi
    rw [Nat.mul_succ] at t
    unfold g
    rw [if_pos hi]
    refine ⟨by omega,by unfold D at *; omega,?_⟩
    intro x hx
    have d := s_le_of_lt_pow a x (by change x < D; omega)
    unfold F

    split
    · rw [Nat.mul_succ]; omega
    omega
  unfold g
  rw [if_neg hi,if_neg (by omega : ¬i+1<N)]
  refine ⟨by omega,by unfold D at *; omega,?_⟩
  intro x hx
  have c := cost_mod (p := j) (i := i) (by omega)
  change 1+s (i%N) ≤ s i at c
  have d := hf ((i+1)%N) (Nat.mod_lt _ hn)
  unfold F
  by_cases l : x < D
  · have := s_le_of_lt_pow a x l
    omega
  let z := x-D
  have hz : z ≤ f (i%N) := by unfold z; omega
  have e := s_prefix 1 a z (by omega)
  rw [Nat.one_mul,small 1 (by decide),show 3^a+z=x by unfold z D at *; omega] at e
  have t := b.2.2 z hz
  have le : f (i%N+1) ≤ f ((i+1)%N) := by
    by_cases last : i%N+1=N
    · rw [last]
      exact Nat.le_trans hend d.1
    rw [← Nat.mod_add_mod i N 1,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
    exact Nat.le_refl _
  unfold F z at t
  unfold z at e
  omega

open Base

/-- The 729 successive inputs, packed in seven-bit fields. -/
def sequence48 (i : Nat) :=
  (541383966567043791005867789326443360352917797111532840122673550196649652536352994402473051599139703331481896862726506029516028927214963437781502614380493516021556742787233761516258225132153743157539893090016292760521926693119704930224302841828093972060833910643786034849539233806683982648333109001398643841329709784076912999209410388360663150884532359375814295834506928925771652791410388165338701024455788883935904659007689910578526010894408726899036772287177110749054809633174131464668937880193425351793158273064754576821284453414026579029740333968244526429401295260539663718529781769432432397162433862896368968937596990211558104403252210092924490831574215360145156448149874344178668315388431856103887241233394006935569836862401271412173693213616663514634955783364757836908452950169863573397132413742443494011732160321598131633321517383723803224890221430657814775485883576128682573476717861819612697775488741918041037280533767991241550524786662430351017996616663406908912857465304669019414202066045027237626961363345890309401863952128147777201956184291518982624776367058417476502791009918623426899624007465977701032370432240037912044541518190524346277515871074111496429700363578775869646536158998748772660052811328536018657612146781462114090088251789209852277811751467731888342120686720149412264109782378309790777848148770883328788006241571939082502606529427673381268190804052918890686310787983213490388548150808457221597603262940782816351336877824116183912845698601558591190909600334069303041321169717298227147356380731412693115623984 >>> (7*(i%729)))%128

def check48 (i : Nat) :=
  decide (48 ≤ sequence48 i) && decide (sequence48 i ≤ 93) &&
    allN (fun d => let x := sequence48 i - d
                   decide (x+ds x ≤ sequence48 (i+1) + ds i)) 11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem ok48 : allN check48 729 = true := by decide +kernel

theorem cycle48 : Cycle 48 93 (3^6) := by
  refine ⟨sequence48,by decide +kernel,?_⟩
  intro i hi
  have a := allN_spec ok48 i hi
  simp only [check48,ds_eq,Bool.and_eq_true,decide_eq_true_eq] at a
  refine ⟨a.1.1,a.1.2,?_⟩
  intro x hx
  unfold F
  by_cases h : sequence48 i-x < 11
  · have t := of_decide_eq_true (allN_spec a.2 _ h)
    rwa [show sequence48 i-(sequence48 i-x) = x by omega] at t
  have t := of_decide_eq_true (allN_spec a.2 0 (by decide))
  have b := s_le_of_lt_pow 5 x (by change x < 243; omega)
  omega

theorem lin25 (m : Nat) (hm : 5 ≤ m) : 25*m+30 ≤ 3^m := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

theorem forward (p : Nat) (hp : 4 ≤ p) : Fwd (3^p) (3^(3*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases tiny : p ≤ 5
    · have l : 3^p ≤ 3^5 := Nat.pow_le_pow_right (by decide) tiny
      exact liftFwd p 11 6 48 93 (by omega) (by decide) (by decide) (by omega) cycle48
    by_cases sm : p ≤ 15
    · have l : 3^p ≤ 3^15 := Nat.pow_le_pow_right (by decide) sm
      exact liftFwd p 16 6 48 93 (by omega) (by decide) (by decide) (by omega) cycle48
    obtain ⟨m,b,c⟩ := exponent (6*p) (by omega)
    have hm : 3 ≤ m := by
      by_cases h : m+1 ≤ 3
      · have t : 3^(m+1) ≤ 3^3 := Nat.pow_le_pow_right (by decide) h
        omega
      omega
    have hj : 2*(3*(m+1))+2 ≤ 2*p := by
      by_cases h : m < 5
      · omega
      have := lin25 m (by omega)
      omega
    have cyc := closeCycle (ih (m+1) (by omega) (by omega)) hj
    refine liftFwd p (3*p-1) (2*p) _ _ ?_ (by omega) ?_ (by omega) cyc
    · have l := linear (p-1) (by omega)
      have b1 : 3^p ≤ 3^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
      have b2 := Nat.mul_lt_mul_of_pos_right (show 1+2*(3*p-1)<3^(p-1) by omega)
        (Nat.pow_pos (by decide : 0 < 3) (n := 2*p))
      rw [← Nat.pow_add,show p-1+2*p=3*p-1 by omega,Nat.add_mul,Nat.one_mul] at b2
      omega
    · have b1 : 3^(3*(m+1)+1) ≤ 3^(3*p-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at b1
      have := grows (3*(m+1))
      omega

end Ternary

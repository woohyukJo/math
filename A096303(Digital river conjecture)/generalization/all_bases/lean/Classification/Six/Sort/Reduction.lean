import Classification.Six.Sort.Transport

namespace Classification.Six.Sort
open Clock

variable {e h V N n x u v i : Nat} {w : Int} {f : Nat → Nat}

/-- The first two coefficients reduce the four nonzero phases to
    a small value in comparison class B. -/
theorem sorted (s : Scale h f) (input : Input h v) :
    ∃ w, Carry h f 1 0 w ∧ R.Reaches (ordinary h) v (2*6^(h+h)+pos R h 0 w) := by
  obtain ⟨low,unit,sep⟩ := input
  let a := if v%5=0 ∨ v%5=2 then 1 else 2
  have size := ample s
  have g : State h f 2 a 0 ((6^h:Nat)-1-(v:Int)) := by
    have := s.low (6^h-1-0)
    refine ⟨by decide,Nat.zero_le _,by omega,by omega,by intro;omega,?_⟩
    have := power h
    unfold Signed side a
    simp only [Nat.zero_mod,if_true];split <;> omega
  obtain ⟨p,z,t,r,sm⟩ := two s g (fun h => sep (by unfold a at h;split at h <;> omega))
  obtain ⟨b,next,q,small⟩ := one s (switch s t) sm
  unfold Walk at r q
  rw [boundaryPoint t.top] at r
  rw [lastPoint next.top] at q
  have origin : point h 2 0 ((6^h:Nat)-1-(v:Int))=v := by
    rw [point,show 2-2=0 by decide,Nat.zero_mul,Nat.zero_add]
    exact Clock.start R _ _
  rw [origin] at r
  refine ⟨b,?_,R.reachTrans r q⟩
  have floor := next.endFloor rfl
  have := s.low (6^h-1-0)
  apply Carry.ofSmall (by decide) (by omega) (by omega) _ small
  have label := next.tag.2
  have := power h
  have even : 2 ∣ 6^h := Nat.dvd_trans (by decide : 2 ∣ 6^1)
    (Nat.pow_dvd_pow 6 (by have := s.big;omega))
  unfold sign side at *
  rw [if_pos (by omega : 6^h%2=0)] at label
  rw [if_pos (by decide : 0%2=0)]
  omega

theorem atThree (s : Scale h f) (l : Layout e h V N n)
    (input : Input h v) (hit : R.Reaches e x (6*V*6^(h+h)+v)) :
    ∃ u≤6*h, inA (u+R.s 2) ∧ R.Reaches e x ((6*V+3)*6^(h+h)+u) := by
  obtain ⟨w,g,r⟩ := sorted s input
  have size := ample s
  have p : (pos R h 0 w:Int)=((0+1)*6^h:Nat)-1-w := posEq R _ (g.valid s).2
  rw [show 0+1=1 by decide,Nat.one_mul] at p
  have := (g.bound s).2
  have place : 6^(h+h)≤6^(h+h+1) := R.pow_mono (Nat.le_succ _)
  have room : 6^h≤6^(h+h) := R.pow_mono (Nat.le_add_right _ _)
  have large : 2*6^(h+h)+pos R h 0 w<6^(h+h+1) := by rw [Nat.pow_succ];omega
  rw [← l.main] at r
  have lift := R.prefixReach r large
  have mul : V*R.b^(h+h+1)=6*V*6^(h+h) := by
    change V*6^(h+h+1)=_
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm V]
  rw [mul,← Nat.add_assoc _ _ (pos R h 0 w),← Nat.add_mul] at lift
  obtain ⟨u,b,tag,t⟩ := traverse s g
  have d := l.shifts 2 (by decide)
  rw [R.small 2 (by decide)] at d
  rw [show localDrift h 1=e+R.s (6*V+2) by unfold localDrift;unfold ordinary at d;omega] at t
  rw [R.small 2 (by decide)]
  have endAt := Gate.crossLift R t
  rw [Nat.add_assoc (6*V) 2 1] at endAt
  exact ⟨u,b,by rw [show u+2=u+1+1 by omega];exact tag,R.reachTrans (R.reachTrans hit lift) endAt⟩

theorem continueTo (s : Scale h f) (l : Layout e h V N n) (input : Input h v)
    (hit : R.Reaches e x (6*V*6^(h+h)+v)) (lo : 3≤i) (hi : i≤18) :
    ∃ u≤6*h, inA (u+R.s (i-1)) ∧ R.Reaches e x ((6*V+i)*6^(h+h)+u) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases first : i=2
    · subst i;exact atThree s l input hit
    obtain ⟨u,b,tag,p⟩ := ih (by omega) (by omega)
    have a : inA (u+R.s i-1) := by
      have := residue i
      have := residue (i-1)
      have := R.s_pos i (by omega)
      unfold inA at *;omega
    rw [Nat.add_sub_cancel]
    exact moveBlock l s (by omega) hi b a p

def inner (m : Nat) := 6^m-5*m-4
def length (m : Nat) := 6^m+1+((m+1)+(m+1))

/-- All nonzero starts in a growing initial range visit a short interval
    at a common carry, with shifted residues 1 or 4. -/
theorem reduction : ∃ L, ∀ m≥L, ∀ e n, e+n+100≤m → ∃ N,
    e+R.s N=inner m ∧ ∀ x≤n, (x+e)%5≠0 →
      ∃ u≤6*(m+1), inA (u+inner m) ∧ R.Reaches e x (N*6^(length m)+u) := by
  obtain ⟨L,run⟩ := first
  obtain ⟨M,roof⟩ := scales
  refine ⟨L+M+96,?_⟩
  intro m hm e n big
  obtain ⟨V,N,h,cut,room,prior,prev,main,shifts,endAt,d⟩ :=
    place (by omega : 96≤m+1) (by omega : e+n+100≤m+1)
  have l : Layout e (m+1) V N n := ⟨h,cut,room,prior,prev,main,shifts,endAt,d⟩
  obtain ⟨f,s⟩ := roof (m+1) (by omega)
  refine ⟨N,d,?_⟩
  intro x hx unit
  obtain ⟨v,input,hit⟩ := run (m+1) (by omega) l hx unit
  obtain ⟨u,b,label,r⟩ := continueTo s l input hit (by decide : 3≤18) (by decide)
  rw [endAt] at r
  refine ⟨u,b,?_,r⟩
  have := power m
  have : 300*m+600<6^m := Reverse.growth R _ (by omega)
  rw [show R.s (18-1)=7 by rw [digEq _ (by decide)];decide] at label
  unfold inA inner at *;omega

end Classification.Six.Sort

import Classification.Decimal.Run
import Classification.Decimal.WindowCheck

namespace Classification.Decimal.Window

variable {x u : Nat} {s : Scale}

theorem checkedMarks (lo : 9675≤x) (hi : x≤10044) (unit : x%3≠0)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  have room : 20000≤10^s.h := by have := s.aLow;have := s.xRoom;omega
  have g := checked
  simp only [batch,Bool.and_eq_true,List.all_eq_true] at g
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := g
  have start := a x (List.mem_range'_1.mpr (by omega))
  rw [Bool.or_eq_true,beq_iff_eq] at start
  obtain ⟨v,l,h⟩ := segment room (by decide) (start.resolve_left unit) hit
  obtain ⟨w,m,j⟩ := segment room (by decide) (b v l) h
  obtain ⟨y,n,k⟩ := segment room (by decide) (c w m) j
  obtain ⟨z,o,r⟩ := segment room (by decide) (d y n) k
  obtain ⟨i,x,t,p⟩ := runSound room (by decide) (e z o) r
  exact endpointSound room t p

private theorem physical (P i w y : Nat) (e : w+1+y=P) :
    ((((i+1)*P:Nat):Int)-1-(w:Int)).toNat=i*P+y := by
  rw [Nat.succ_mul i];omega

private theorem geom (h U V N x : Nat) (cap : x≤N) (balance : N+1=V) (room : V≤10^h) :
    Clock.pos D h (10^h-U+0) ((10^h-V+x:Nat):Int)=(10^h-U)*10^h+(N-x) :=
  physical (10^h) (10^h-U) (10^h-V+x) (N-x) (by omega)

theorem pointEq (s : Scale) (hi : x≤10044) :
    point s.h 0 x=(10^s.h-10000)*10^s.h+(19999-x) := by
  have := s.xRoom
  have := s.aLow
  exact geom s.h 10000 20000 19999 x (by omega) (by decide) (by omega)

theorem eligibleAt (s : Scale) (hi : x≤10044) (unit : ¬3 ∣ point s.h 0 x+Clock.drift D s.h 2) :
    x%3≠0 := by
  have pow : 10^s.h%3=1 := by
    obtain ⟨k,t⟩ := D.congrS (10^s.h)
    rw [show D.s (10^s.h)=1 from D.powSum _] at t
    change 10^s.h=1+9*k at t
    omega
  have g := Nat.mul_mod (10^s.h-10000) (10^s.h) 3
  rw [pow,Nat.mul_one,Nat.mod_mod] at g
  have := s.xRoom
  have := s.aLow
  have := s.large
  rw [pointEq s hi,Nat.dvd_iff_mod_eq_zero] at unit
  change ¬((10^s.h-10000)*10^s.h+(19999-x)+(10^s.h-9*s.h-2))%3=0 at unit
  omega

theorem fromWindow (lo : 9675≤x) (hi : x≤10044)
    (unit : decLabel ((u+Clock.drift D s.h 2)%9)=1)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  refine checkedMarks lo hi (eligibleAt s hi ?_) hit
  obtain ⟨j,eq⟩ := hit
  have h : decLabel ((point s.h 0 x+Clock.drift D s.h 2)%9)=1 := by
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2≤D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact unit
  rw [decimalLabel] at h
  intro e
  have := Nat.dvd_gcd e (by decide : 3 ∣ 9)
  rw [h] at this
  omega

end Classification.Decimal.Window

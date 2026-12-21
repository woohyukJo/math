import Classification.OctalEarlyCopy
import Classification.OctalEarlyApproach
import Classification.OctalSplit

namespace Classification.Octal.Early
open Ascend Envelope

variable {m p q i x : Nat}

theorem legOne (hm : 4≤m)
    (pair : p=3 ∧ q=8 ∨ p=12 ∧ q=24 ∨ p=4 ∧ q=16)
    (time : i≤p*8^m) (since : p/8*8*8^m≤i)
    (high : q*8^m≤x) (tag : Tagged 1 3 0 i x) :
    ∃ y, (q+(8-p%8)-1)*8^m≤y ∧ Path 3 i x ((p+(8-p%8))*8^m) y := by
  obtain ⟨t,z,lim,top,g⟩ := transfer hm (by omega) time since high
  obtain ⟨j,w,b,h,r⟩ := localOne hm pair lim top ((fromPath g).tagged tag)
  have lt := r.order
  have low : (p+(8-p%8))*8^m≤j+5*8^m := by
    rw [Nat.add_mul p]
    have := Nat.mul_le_mul_right (8^m) (by omega : 8-p%8≤5)
    omega
  obtain ⟨y,hy,path⟩ := hold hm (by omega) b low h
  exact ⟨y,hy,g.trans (r.trans path)⟩

theorem legCopy (hm : 4≤m) (pair : p=9 ∧ q=16 ∨ p=1 ∧ q=8) (old : Claim (m+1))
    (time : i≤p*8^m) (since : p/8*8*8^m≤i)
    (high : q*8^m≤x) (tag : Tagged 1 3 0 i x) :
    ∃ j y, p*8^m≤j ∧ j≤(p+3)*8^m ∧ (q+8)*8^m≤y ∧ Path 3 i x j y := by
  obtain ⟨t,z,lim,top,g⟩ := transfer hm (by omega) time since high
  obtain ⟨j,y,b,h,r⟩ := copy pair old lim top ((fromPath g).tagged tag)
  have := r.order
  exact ⟨j,y,by omega,b,h,g.trans r⟩

theorem raise (hm : 4≤m) (old : Claim (m+1)) : Claim (m+2) := by
  intro i x time tag
  obtain ⟨j,z,t,h,r⟩ := old i x time tag
  rw [show m+1-1=m by omega] at t
  rw [Nat.pow_succ'] at h
  obtain ⟨w,b,g⟩ := legOne (p:=3) (q:=8) hm (by decide) t (by simp) h
    ((fromPath r).tagged tag)
  change 12*8^m≤w at b
  change Path _ _ _ (8*8^m) _ at g
  have r1 := r.trans g
  obtain ⟨j1,v,t1,h1,u⟩ := quick (p:=8) (q:=9) hm (by decide) (by omega : 9*8^m≤w)
    ((fromPath r1).tagged tag)
  change 16*8^m≤v at h1
  have := u.order
  have r2 := r1.trans u
  obtain ⟨j2,v2,l2,t2,h2,g2⟩ := legCopy (p:=9) (q:=16) hm (by decide) old t1
    (by change 8*8^m≤j1;omega) h1 ((fromPath r2).tagged tag)
  have r3 := r2.trans g2
  obtain ⟨v3,h3,g3⟩ := legOne (p:=12) (q:=24) hm (by decide) t2
    (by change 8*8^m≤j2;omega) h2 ((fromPath r3).tagged tag)
  change 27*8^m≤v3 at h3
  change Path _ _ _ (16*8^m) _ at g3
  have r4 := r3.trans g3
  have e : 8^(m+1)=8*8^m := Nat.pow_succ'
  have clock : 16*8^m=2*8^(m+1) := by rw [e];omega
  rw [clock] at r4
  obtain ⟨j4,v4,t4,h4,g4⟩ := quick (p:=2) (q:=3) (show 4≤m+1 by omega) (by decide)
    (by omega : 3*8^(m+1)≤v3) ((fromPath r4).tagged tag)
  rw [show m+2-1=m+1 by omega,show 8^(m+2)=8*8^(m+1) from Nat.pow_succ']
  exact ⟨j4,v4,t4,h4,r4.trans g4⟩

theorem all (hm : 5≤m) : Claim m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases start : m=5
    · subst m;exact fun _ _ t g => base t g
    have r := raise (by omega : 4≤m-2) (ih (m-2+1) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 2≤m)] at r

end Classification.Octal.Early

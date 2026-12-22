import Classification.OctalHighCopy

namespace Classification.Octal.High
open Ascend Envelope
variable {m x : Nat}

theorem raise (hm : 3≤m) (old : Claim m) : Claim (m+1) := by
  intro x near tag
  obtain ⟨i,v,s,h,p⟩ := start hm near
  obtain ⟨j,w,t,k,r⟩ := legTwo hm (p:=2) (q:=64) (by decide) s h ((fromPath p).tagged tag)
  obtain ⟨z,b,u⟩ := hold (q:=70) hm (by decide) t k
  have g := p.trans (r.trans u)
  obtain ⟨y,top,a⟩ := copy (q:=64) hm old (by decide) b ((fromPath g).tagged tag)
  have path := g.trans a
  change 83*8^m≤y at top
  rw [show 16*8^m=2*8^(m+1) by rw [Nat.pow_succ'];omega] at path
  obtain ⟨l,z,lim,high,q⟩ := quick (p:=2) (q:=10) (by omega : 4≤m+1) (by decide)
    (by rw [Nat.pow_succ'];omega : 10*8^(m+1)≤y) ((fromPath path).tagged tag)
  exact ⟨l,z,lim,high,path.trans q⟩

theorem allowance (hm : 74≤m) (b : 6*8^m≤x+35*(m+1)) : Near m (6*8^m) x := by
  let t := m/4
  have e : 4*t≤m ∧ m≤4*t+3 := by unfold t;omega
  have g : 300*t+600<8^t := Reverse.growth O _ (by omega)
  have : 8^t≤8^m := O.pow_mono (by omega : t≤m)
  refine ⟨35*(m+1),7*t,by omega,by omega,?_,by omega⟩
  intro z h
  exact O.lowDigits t _ (by change z<8^t;omega)

theorem finalLeg (hm : 4≤m) (a : Claim m) (b : Claim (m+1))
    (near : Near m (6*8^m) x) (tag : Tagged 2 3 0 0 x) :
    ∃ j y, j≤3*8^(m+2) ∧ 8^(m+3)≤y ∧ Path 3 0 x j y := by
  obtain ⟨i,v,s,h,p⟩ := extend (by omega) a near tag
  obtain ⟨z,k,u⟩ := hold (q:=21) (by omega) (by decide) s h
  have path := p.trans u
  obtain ⟨V,S,hi,size,_⟩ := k
  rw [← Nat.pow_succ'] at path
  obtain ⟨l,y,t,top,q⟩ := quick (p:=1) (q:=2) (by omega : 4≤m+1) (by decide)
    (by rw [Nat.pow_succ'];omega : 2*8^(m+1)≤z) (by rw [Nat.one_mul];exact (fromPath path).tagged tag)
  rw [Nat.one_mul] at q
  have tr := path.trans q
  obtain ⟨j,w,lim,reach,r⟩ := legTwo (by omega : 3≤m+1) (p:=2) (q:=8) (by decide)
    t top ((fromPath tr).tagged tag)
  obtain ⟨w',low,d⟩ := hold (q:=14) (by omega) (by decide) lim reach
  have trace := tr.trans (r.trans d)
  obtain ⟨y',high,g⟩ := copy (q:=8) (by omega) b (by decide) low ((fromPath trace).tagged tag)
  have full := trace.trans g
  change 27*8^(m+1)≤y' at high
  rw [show 16*8^(m+1)=2*8^(m+2) by rw [show 8^(m+2)=8*8^(m+1) from Nat.pow_succ'];omega] at full
  obtain ⟨n,f,stop,hit,last⟩ := quick (p:=2) (q:=3) (by omega : 4≤m+2) (by decide)
    (by rw [show 8^(m+2)=8*8^(m+1) from Nat.pow_succ'];omega : 3*8^(m+2)≤y') ((fromPath full).tagged tag)
  rw [show 8^(m+3)=8*8^(m+2) from Nat.pow_succ']
  exact ⟨n,f,stop,hit,full.trans last⟩

end Classification.Octal.High

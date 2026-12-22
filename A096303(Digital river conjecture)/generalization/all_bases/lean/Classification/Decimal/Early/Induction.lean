import Classification.Decimal.Early.Base
import Classification.Decimal.Early.Translate
import Classification.Decimal.Early.Physical

namespace Classification.Decimal.Early
open Ascend

theorem promote {m : Nat} (hm : 3≤m) (fast : Fast (m+1)) : Fast (m+2) := by
  intro i x hi ph
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤m-1)
  have pow : 10^m=10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  obtain ⟨t,z,hz,top,p⟩ := fast hi ph
  rw [Nat.add_sub_cancel] at hz
  rw [Nat.pow_succ'] at top
  obtain ⟨u,v,lo,lim,high,q⟩ := goThree (a:=3) (b:=10) hm (by decide)
    (by omega) hz top (p.phase ph)
  obtain ⟨w,hw,r⟩ := hold (a:=10) (b:=17) hm (by decide) (by omega) lim high
  have first := p.trans (q.trans r)
  obtain ⟨j,y,time,up,f⟩ := sprint (a:=10) (b:=11) (N:=9) (t:=0) (x:=w) hm
    (by decide) (by decide) (by omega) (first.phase ph)
  have next := first.trans f
  have := f.order
  obtain ⟨k,l,start,stop,bound,g⟩ := goFive (a:=11) (b:=20) hm fast (by decide)
    (by omega) (by omega) up (next.phase ph)
  have middle := next.trans g
  obtain ⟨a,b,beginAt,endAt,head,h⟩ := goThree (a:=14) (b:=30) hm (by decide)
    (by omega) stop bound (middle.phase ph)
  obtain ⟨d,hd,s⟩ := hold (a:=20) (b:=36) hm (by decide) (by omega) endAt head
  have finish := middle.trans (h.trans s)
  obtain ⟨t',z',ht',hz',last⟩ := sprint (a:=20) (b:=30) (N:=70) (t:=0) (x:=d) hm
    (by decide) (by decide) (by omega) (finish.phase ph)
  rw [show m+2-1=m+1 by omega,show 10^(m+2)=100*10^m by rw [Nat.pow_add,Nat.mul_comm],Nat.pow_succ']
  exact ⟨t',z',by omega,by omega,finish.trans last⟩

theorem fast {h : Nat} (hh : 4≤h) : Fast h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases eq : n=3
    · subst n;exact fun t p => base t p
    have b := promote (by omega : 3≤n-1)
    rw [Nat.sub_add_cancel (by omega : 1≤n),show n-1+2=n+1 by omega] at b
    exact b (ih (by omega))

theorem jump {m : Nat} (hm : 64≤m) : Jump m := by
  intro x low ph
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤m-1)
  have pow : 10^m=10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  have large : 3≤m := by omega
  obtain ⟨i,z,time,top,p⟩ := climb hm low ph
  obtain ⟨j,v,lo,hi,up,q⟩ := goFive (a:=1) (b:=10) large (fast (by omega))
    (by decide) (by omega) (by omega) top (p.phase ph)
  have path := p.trans q
  obtain ⟨k,w,start,stop,high,r⟩ := goThree (a:=4) (b:=20) large (by decide)
    (by omega) hi up (path.phase ph)
  obtain ⟨b,hb,g⟩ := hold (a:=10) (b:=26) large (by decide) (by omega) stop high
  have first := path.trans (r.trans g)
  obtain ⟨u,y,lim,hit,last⟩ := sprint (a:=10) (b:=20) (N:=80) (t:=0) (x:=b) large
    (by decide) (by decide) (by omega) (first.phase ph)
  exact ⟨u,y,by omega,by omega,first.trans last⟩

end Classification.Decimal.Early

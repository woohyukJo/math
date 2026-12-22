import Classification.Seven.Early.Steps

namespace Classification.Seven.Early

/-- The larger branch crosses by clock 2P/7. The allowance of
    7h+2 covers a first arrival just below the spatial level. -/
theorem trigger {h x : Nat} (hh : 102≤h) (low : 7^(h-2)≤x+7*h+2)
    (tag : Tagged 3 0 0 x) : Hit 3 0 x (2*7^(h-1)) (7^h) := by
  let n := h-2
  have hn : 100≤n := by unfold n;omega
  have e : h=n+2 := by unfold n;omega
  obtain ⟨j,v,t,p⟩ := initialRise hn (by rw [← e];exact low)
  have input : Turn n 0 x 0 1 := ⟨j,v,t,by rw [Nat.zero_mul,Nat.zero_add,Nat.one_mul];exact p⟩
  have order : 3≤n := by omega
  have first : Land n 0 x 0 1 7 :=
    rush (l:=1) (w:=6) order tag input (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := first.turn order (by unfold Pair;decide) (by decide +kernel)
  have b : Land n 0 x 1 4 14 :=
    follow order tag a (by decide +kernel) (by decide +kernel) (by decide +kernel) (stage (by omega))
  have c := b.turn order (by unfold Pair;decide) (by decide +kernel)
  have d : Land n 0 x 4 7 17 :=
    walk (l:=3) order tag c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have last := d.lower order (by decide +kernel) (by decide +kernel : 14≤17-1)
  have top : Land n 0 x 7 14 49 :=
    rush (l:=7) (w:=35) order tag last (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨i,y,_,time,hit,r⟩ := top
  have q : 7^(h-1)=7*7^n := by rw [show h-1=n+1 by omega,Nat.pow_succ']
  have endp : 7^h=49*7^n := by rw [e,Nat.pow_add,Nat.mul_comm]
  exact ⟨i,y,by omega,by omega,r⟩

end Classification.Seven.Early

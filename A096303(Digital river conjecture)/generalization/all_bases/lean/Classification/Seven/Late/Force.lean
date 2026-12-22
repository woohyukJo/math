import Classification.Seven.Late.Rise

namespace Classification.Seven.Late

variable {n m e i x : Nat}

theorem finish (hn : 2≤n) (time : i≤7^n) (low : i+1≤x+2)
    (tag : Tagged 2 0 i x) : Hit n e i x := by
  obtain ⟨j,y,t,h,p⟩ := Seven.exit (.inr rfl) tag (Nat.pow_dvd_pow 7 hn) time low
  exact ⟨j,y,t,h,ofPath _ _ p⟩

theorem short (hm : 1≤m ∧ m≤2) (he : e≤1) (time : i≤7^m) (tag : Tagged 2 0 i x) :
    Hit (m+2) e i x := by
  obtain ⟨j,y,_,lt,t,p⟩ := start hm.1 he time tag
  obtain ⟨k,v,lim,low,q⟩ := small (by omega) (lt (by omega)) t
  obtain ⟨l,u,b,top,r⟩ := finish (e:=e) (by omega : 2≤m+2) lim low (q.tag t)
  exact ⟨l,u,b,top,(p.trans (ofPath _ _ q)).trans r⟩

/-- A nonnegative entry by the first forty-ninth forces a hit
    before the end, even if the signed trajectory temporarily dips. -/
theorem force {m e i x : Nat} (he : e≤1) (time : i≤7^m) (tag : Tagged 2 0 i x) :
    Hit (m+2) e i x := by
  induction m generalizing e i x with
  | zero =>
    exact finish (by decide) (by omega) (by omega) tag
  | succ m ih =>
    by_cases sm : m+1≤2
    · exact short (by omega) he time tag
    obtain ⟨t,y,lo,hit,p⟩ := rise (by omega : 3≤m+1) he time tag
    change 7^(m+2)≤y at hit
    have ph := tagEnd tag p
    have newTag : Tagged 2 0 t (y-7^(m+2)) := by
      apply Tagged.shift (C:=7^(m+2))
      rw [Nat.add_sub_of_le hit]
      exact ph
    obtain ⟨j,v,clock,top,r⟩ := ih (by decide : 0≤1) lo newTag
    obtain ⟨k,w,lim,high,q⟩ := copy (e:=e) r clock top
    rw [show ((7^(m+2):Nat):Int)+(↑(y-7^(m+2)) : Int)=(y:Int) by omega] at q
    have g := p.trans q
    have more : 7^(m+1+2)=7*7^(m+2) := Nat.pow_succ'
    obtain ⟨l,u,b,a,s⟩ := finish (e:=e) (by omega : 2≤m+1+2) (by omega : k≤7^(m+1+2))
      (by omega : k+1≤w+2) (tagEnd tag g)
    exact ⟨l,u,b,a,g.trans s⟩

end Classification.Seven.Late

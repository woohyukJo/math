import Classification.Decimal.PairCycle.Sync.Repair
import Classification.Decimal.PairCycle.Sync.Delay
import Classification.Decimal.PairCycle.Sync.GapStart

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {i j m x y : Nat}

theorem wait120 (pos : 0<i) (low : x+6500≤1000000) (time : j≤i+120)
    (q : Track 1 0 i x j y) : y<1000000 := by
  suffices y≤x+54*(j-i) by omega
  induction q with
  | start => omega
  | @step t v w past le _ ih =>
    have := past.time
    have := ih (by omega)
    have := D.s_pos t (by omega)
    have : D.s v≤54 := D.lowDigits 6 _ (by change v<1000000;omega)
    omega

theorem narrow (hm : 6≤m) (lo : 10^m≤i) (hi : j≤10^(m+1))
    (low : x+6500≤1000000) (tag : Stamp 3 1 0 i x) (q : Track 1 0 i x j y) :
    y≤1001330 := by
  by_cases top : y<1000000
  · omega
  have pos : 0<10^m := D.pow_pos _
  have eq : 2+0=1+D.s 1000000+0 := by rw [show D.s 1000000=1 from D.powSum 6]
  suffices g : ∃ t v, 10^m+120≤t ∧ v≤54 ∧ Stamp 3 2 0 t v ∧
      Track 2 0 t v j (y-1000000) by
    obtain ⟨t,v,time,b,h,p⟩ := g
    have := delay hm time hi b h p;omega
  induction q with
  | start => omega
  | @step t v w past le e ih =>
    have a := past.time
    have full := Track.step past le e
    by_cases under : v<1000000
    · have after : 10^m+120≤t+1 := by
        by_cases early : t+1≤i+120
        · have := wait120 (by omega) low early full;omega
        omega
      have : D.s v≤54 := D.lowDigits 6 _ (by change v<1000000;omega)
      exact ⟨t+1,_,after,by omega,(tag.last full).excess eq (by omega),.start⟩
    obtain ⟨u,b,lim,small,r,h⟩ := ih (by omega) under
    have d := D.subadd 1000000 (v-1000000)
    rw [Nat.add_sub_of_le (by omega : 1000000≤v)] at d
    rw [Envelope.excessPhase eq (by omega : 1000000≤v),
        Envelope.excessPhase eq (by omega : 1000000≤w)] at e
    exact ⟨u,b,lim,small,r,.step h (by omega) e⟩

theorem renew (hm : 6≤m) (lo : 10^m≤i) (small : x+6500≤1000000)
    (late : 10^m<i → x≤40000) (tag : Stamp 3 1 0 i x)
    (q : Track 1 0 i x (10^(m+1)) y) : y+6500≤1000000 := by
  have scale : 10^(m+1)=10*10^m := Nat.pow_succ'
  have size : 1000000≤10^m := D.pow_mono hm
  by_cases last : 10^(m+1)≤i+1000
  · exact repair (by omega) last (.inl (late (by omega))) tag q
  obtain ⟨z,l,r⟩ := q.cutAt (by omega : i≤10^(m+1)-1000) (by omega)
  have h := narrow hm lo (by omega) small tag l
  exact repair (by omega) (by omega) (.inr ⟨by omega,h⟩) (tag.last l) r

theorem fixedGap (hm : 6≤m) (small : x≤40000) (p : Lag i x (10^m) y) :
    y+6500≤1000000 := by
  induction m generalizing y with
  | zero => omega
  | succ m ih =>
    by_cases base : m=5
    · subst m;exact gapStart small p
    by_cases late : 10^m≤i
    · exact renew (by omega) late (by omega) (fun _ => small) p.tag p.track
    obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^m) (D.powStrict (by omega : m<m+1))
    exact renew (by omega) (Nat.le_refl _) (ih (by omega) b) (by intro;omega) r.tag r.track

end Classification.Decimal.PairCycle.Sync

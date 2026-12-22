import Classification.Seven.Rows.Small
import Classification.Seven.Rows.Quiet
import Classification.Seven.Rows.Again
import Classification.Seven.Rows.Split
import Classification.Seven.Rows.Large
import Classification.Seven.Rows.Fresh

namespace Classification.Seven.Rows

variable {h c b i u : Nat} {v : Nat → Int} {f : Nat → Nat}

theorem bigFour (g : Flow h 4 v) (low : ((7^(h-2):Nat):Int)≤v (7^(h-1))+(7*h:Nat)+1) :
    ∃ i, 7^(h-1)≤i ∧ i<3*7^(h-1) ∧ Repeat h 4 i (v i) := by
  have hh := g.big
  have big : 300*(h-2)+600<7^(h-2) := Reverse.growth R _ (by omega)
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have pos : 0<7^(h-1) := R.pow_pos _
  let x := (v (7^(h-1))).toNat
  have start : v (7^(h-1))=(x:Int) := by unfold x;omega
  have tag : Tagged 4 0 (7^(h-1)) x := (g.code _ (by omega : 7^(h-1)≤7^h)).tag (by omega)
  have co : 4+R.s 0=3+R.s (7^(h-1)) := by
    rw [R.s_zero,show R.s (7^(h-1))=1 from R.powSum _]
  have localTag : Tagged 3 0 0 x :=
    Early.tagLift co (by rw [Nat.add_zero,Nat.zero_add];exact tag)
  obtain ⟨j,y,hi,hit,p⟩ := Early.trigger (by omega : 102≤h) (by omega) localTag
  obtain ⟨k,z,lim,top,q⟩ := Early.lift
    (fun _ t => by
      have := Early.splitPrefix (h-1) (by decide : Early.clean 1 2=true) t
      rwa [Nat.one_mul] at this)
    (fun _ _ => by rw [Nat.zero_add,R.s_zero,Nat.zero_add]) co hi hit p
  rw [Nat.add_zero,Nat.zero_add] at q
  rw [Nat.zero_add] at top
  obtain ⟨t,a,b,r⟩ := forced g start (by omega : k≤7^h) top q
  exact ⟨t,a,by omega,r⟩

theorem smallReset (g : Flow h c v) (time : i<7^h) (rep : Repeat h c i (v i)) :
    (v (i+1)).toNat≤4*7^(h-3)+7^(h-19) := by
  have : 0<7^(h-19) := R.pow_pos _
  have := afterReset g time rep
  have := g.big
  have : 300*(h-3)+600<7^(h-3) := Reverse.growth R _ (by omega)
  omega

theorem blockFour (s : Scale h f) (g : Flow h 4 v) :
    ∃ j, 7^(h-1)≤j ∧ j≤3*7^(h-1) ∧ (v j).toNat≤4*7^(h-3)+7^(h-19) := by
  rcases split s g with high|low
  · obtain ⟨i,lo,early,rep⟩ := bigFour g high
    have : 7^h=7*7^(h-1) := by
      rw [← Nat.pow_succ',show (h-1).succ=h by have := g.big;omega]
    exact ⟨i+1,by omega,early,smallReset g (by omega) rep⟩
  exact ⟨7^(h-1),by omega,by omega,low⟩

theorem blockThree (g : Flow h 3 v) (init : v 0=((7^h:Nat):Int)-1-u)
    (start : Domain h 3 u) :
    ∃ j, j≤7^(h-1) ∧ (v j).toNat≤4*7^(h-3)+7^(h-19) := by
  have hh := g.big
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  rcases start with small|⟨near,_⟩
  · obtain ⟨j,t,r⟩ := largeEntry g (.inr rfl) (by simp;omega)
    change j<7^(h-1) at t
    exact ⟨j+1,t,smallReset g (by omega) r⟩
  have : 7^(h-5)≤7^(h-3) := R.pow_mono (by omega : h-5≤h-3)
  have : 0<7^(h-19) := R.pow_pos _
  exact ⟨0,by omega,by omega⟩

end Classification.Seven.Rows

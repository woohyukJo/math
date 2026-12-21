import Classification.Decimal.PairCycle.Sort.Calm

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h p i j x y v : Nat} {w z : Int} {f : Nat → Nat}

def Arrive (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) :=
  ∃ p z, State h f 1 p (10^h) z ∧ Walk h 1 i w (10^h) z ∧ (p=3 → z.toNat≤floor h)

theorem Arrive.prepend (q : Walk h 1 i w j z) (g : Arrive h f j z) :
    Arrive h f i w := by
  obtain ⟨p,v,a,r,c⟩ := g
  exact ⟨p,v,a,q.trans r,c⟩

theorem lateThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (late : cut h≤i) (lo : x≤9*h+1) : Arrive h f i x := by
  have low : Small h 1 i (x:Nat) := beginSmall g (.inr late) (by have := ample s;omega)
  obtain ⟨z,a,r,lim⟩ := finishSmall s g (.inr late) low
  exact ⟨3,z,a,r,fun _ => lim⟩

theorem six (s : Scale h f) (g : State h f 1 6 i (x:Nat)) (lo : x≤9*h+1) :
    Arrive h f i x := by
  rcases finishOrReset (w:=(x:Int)) s g (by omega) with ⟨z,a,q⟩|⟨j,⟨_,v,b,c,r⟩,d⟩
  · exact ⟨6,z,a,q,by omega⟩
  have gap : (x:Int).toNat+10^(h-1)≤10^h := by
    have := ample s
    rw [show 10^h=10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]]
    omega
  exact (lateThree s c (slow s gap d) b).prepend r

theorem earlyThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (time : i≤1) : Arrive h f i x := by
  have a := g.tag.tag (by omega)
  rw [Int.toNat_ofNat] at a
  have ready : Ready 1 3 i x := by
    unfold Ready Tag at *
    split at a <;> omega
  obtain ⟨_,⟨_,y,low,t,path⟩,_⟩ := force (w:=(x:Int)) s g (by unfold Mode;decide) ready (by omega)
  exact (six s t low).prepend path

theorem one (s : Scale h f) (g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)))
    (sep : p=6 → v≤11*h ∨ 10^(h-1)≤v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  rcases g.tag.1 with e|e
  · subst p
    obtain ⟨j,⟨_,x,lo,a,q⟩,_⟩ := firstReset s g (by unfold Mode;decide)
    exact (six s a lo).prepend q
  subst p
  rcases sep rfl with small|far
  · obtain ⟨i,z,time,t,q,b⟩ := earlyHit s (advancing s) g small
    have lt : i<10^h := by have := ample s;omega
    obtain ⟨_,x,_,a,r⟩ := reset s t lt b
    exact (earlyThree s a time).prepend (q.trans r)
  obtain ⟨j,⟨_,x,lo,a,q⟩,d⟩ := firstReset s g (by unfold Mode;decide)
  have large : 10^(h-1)≤10^h := D.pow_mono (Nat.sub_le h 1)
  exact (lateThree s a (slow s (by omega) d) lo).prepend q

end Classification.Decimal.PairCycle.Sort

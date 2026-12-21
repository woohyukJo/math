import Classification.Six.Sort.Calm

namespace Classification.Six.Sort
open Clock

variable {h p i j x y v : Nat} {w z : Int} {f : Nat → Nat}

def Arrive (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) :=
  ∃ p z, State h f 2 p (6^h) z ∧ Walk h 2 i w (6^h) z ∧ (p=2 → z.toNat≤floor h)

theorem Arrive.prepend (q : Walk h 2 i w j z) (g : Arrive h f j z) :
    Arrive h f i w := by
  obtain ⟨p,v,a,r,c⟩ := g
  exact ⟨p,v,a,q.trans r,c⟩

theorem lateB (s : Scale h f) (g : State h f 2 2 i (x:Nat))
    (late : cut h≤i) (lo : x≤5*h+2) : Arrive h f i x := by
  have low : Small h 2 i (x:Nat) := beginSmall g (.inr late) (by have := ample s;omega)
  obtain ⟨z,a,r,lim⟩ := finishSmall s g (.inr late) low
  exact ⟨2,z,a,r,fun _ => lim⟩

theorem fromA (s : Scale h f) (g : State h f 2 1 i (x:Nat)) (lo : x≤5*h+2) :
    Arrive h f i x := by
  rcases finishOrReset (w:=(x:Int)) s g (by omega) with ⟨z,a,q⟩|⟨j,⟨_,v,b,c,r⟩,d⟩
  · exact ⟨1,z,a,q,by omega⟩
  have gap : (x:Int).toNat+6^(h-1)≤6^h := by
    have := ample s
    rw [show 6^h=6*6^(h-1) by rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]]
    omega
  exact (lateB s c (slow s gap d) b).prepend r

theorem earlyB (s : Scale h f) (g : State h f 2 2 i (x:Nat))
    (time : i≤1) : Arrive h f i x := by
  have ready : i+1≤x+2 := by omega
  obtain ⟨_,⟨_,y,low,t,path⟩,_⟩ := force (w:=(x:Int)) s g (by unfold Mode;decide) ready (by omega)
  exact (fromA s t low).prepend path

theorem two (s : Scale h f) (g : State h f 2 p 0 ((6^h:Nat)-1-(v:Int)))
    (sep : p=1 → v≤6*h ∨ 6^(h-1)≤v) :
    Arrive h f 0 ((6^h:Nat)-1-(v:Int)) := by
  rcases g.tag.1.symm with e|e
  · subst p
    obtain ⟨j,⟨_,x,lo,a,q⟩,_⟩ := firstReset s g (by unfold Mode;decide)
    exact (fromA s a lo).prepend q
  subst p
  rcases sep rfl with small|far
  · obtain ⟨i,z,time,t,q,b⟩ := earlyHit s (advancing s) g small
    have lt : i<6^h := by have := ample s;omega
    obtain ⟨_,x,_,a,r⟩ := reset s t lt b
    exact (earlyB s a time).prepend (q.trans r)
  obtain ⟨j,⟨_,x,lo,a,q⟩,d⟩ := firstReset s g (by unfold Mode;decide)
  have large : 6^(h-1)≤6^h := R.pow_mono (Nat.sub_le h 1)
  exact (lateB s a (slow s (by omega) d) lo).prepend q

end Classification.Six.Sort

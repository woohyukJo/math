import Classification.Six.Rows.Tag
import Classification.Six.Rows.Quiet

namespace Classification.Six.Rows
open Clock

variable {h c p a i j x y M E V : Nat} {w z : Int} {f : Nat → Nat}

def Tail (h c a M E V : Nat) :=
  ∀ ⦃k t u v⦄, M≤k → t≤E → u≤6*h → Tagged a c 0 k u → Track c 0 k u t v →
    v<6^h ∧ (t=E → v≤V)

def Active (h c a M i : Nat) (w : Int) :=
  0≤w → ∃ k u, M≤k ∧ u≤6*h ∧ Tagged a c 0 k u ∧ Track c 0 k u i w.toNat

theorem begin (g : State h f c p i w) (label : Label p a)
    (lo : M≤i) (low : w.toNat≤6*h) : Active h c a M i w :=
  fun pos => ⟨i,w.toNat,lo,low,g.tag.tagged label pos,.start⟩

theorem advanceActive (s : Sort.Scale h f) (g : State h f c p i w)
    (label : Label p a) (r : Tail h c a M E V) (limit : E≤6^h)
    (lo : M≤i) (lt : i<E) (low : Active h c a M i w) :
    State h f c p (i+1) (trial R h c i w) ∧ Walk h c i w (i+1) (trial R h c i w) ∧
      Active h c a M (i+1) (trial R h c i w) := by
  let z := trial R h c i w
  by_cases pos : 0≤w
  · obtain ⟨k,u,time,small,tag,q⟩ := low pos
    have eq : z=w+R.s w.toNat+(c:Nat)-R.s i := by
      unfold z;rw [trial,if_pos pos]
    have path (high : 0≤z) : Track c 0 k u (i+1) z.toNat := by
      apply Track.step q (by omega)
      have := residue w.toNat
      have := residue i
      unfold phase;omega
    have top : z<((6^h:Nat):Int) := by
      by_cases high : 0≤z
      · have := (r time lt small tag (path high)).1;omega
      omega
    obtain ⟨b,t⟩ := stateStep s g (by omega) top
    exact ⟨b,t,fun h' => ⟨k,u,time,small,tag,path h'⟩⟩
  have hh := s.big
  have small : z.toNat≤6*h := by
    have := g.coeff
    unfold z;rw [trial,if_neg pos]
    change (w+(5*h:Nat)+c-R.s (-1-w).toNat-R.s (i+1)).toNat≤6*h
    omega
  have : 300*h+600<6^h := Reverse.growth R _ (by omega)
  obtain ⟨b,t⟩ := stateStep s g (by omega) (by change z<((6^h:Nat):Int);omega)
  exact ⟨b,t,begin b label (by omega) small⟩

theorem continueActive {i : Nat} {w : Int} (s : Sort.Scale h f) (g : State h f c p i w)
    (label : Label p a) (r : Tail h c a M E V) (limit : E≤6^h)
    (lo : M≤i) (time : i≤E) (low : Active h c a M i w) :
    ∃ z, State h f c p E z ∧ Walk h c i w E z ∧ z.toNat≤V := by
  by_cases done : i=E
  · subst i
    refine ⟨w,g,Walk.refl _ _ _ _,?_⟩
    by_cases pos : 0≤w
    · obtain ⟨k,u,clock,small,tag,q⟩ := low pos
      exact (r clock (Nat.le_refl _) small tag q).2 rfl
    omega
  obtain ⟨b,t,u⟩ := advanceActive s g label r limit lo (by omega) low
  obtain ⟨z,high,path,endp⟩ := continueActive s b label r limit (by omega) (by omega) u
  exact ⟨z,high,t.trans path,endp⟩
termination_by E-i
decreasing_by omega

theorem calm {q : Nat} (s : Sort.Scale h f) (g : State h f c p i w)
    (label : Label p a) (lo : q*6^(h-7)≤i)
    (cost : ∀ t, q≤t → t<6^7 → c≤a-1+R.s t)
    (small : w.toNat≤6*h) :
    ∃ z, State h f c p (6^h) z ∧ Walk h c i w (6^h) z ∧ z.toNat≤6*h := by
  have b : Tail h c a (q*6^(h-7)) (6^h) (6*h) := by
    intro k j x y clock time low tag path
    exact quiet s (by unfold Label at label;omega) g.coeff clock cost time low tag path
  exact continueActive s g label b (Nat.le_refl _) lo g.time (begin g label lo small)

end Classification.Six.Rows

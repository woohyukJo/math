import Classification.General.RadixAdjacent

/-! The adjacent-price inequality follows from the same short words as the second signed table. A separate delayed-witness estimate is unnecessary. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

theorem LocalLine.words (a : LocalLine c i f d K) (hb : 128≤b)
    (pos : 1≤f) (cap : f≤b) (line : Price.First c (Price.next c i) f)
    (fail : ¬Physical.Pre.Fast b f (c.Group (Price.next c i))) :
    PreMesh.Words b f (c.Group (Price.next c i)) := by
  obtain ⟨U,H,all⟩ := PreTerminal.stages hb a.span.bound a.low (by omega) (by omega)
    (fun _ le => c.rotates (Price.next c i) le) a.peak line.2 a.delay
  obtain ⟨N,deep,P,fixed⟩ := PreTag.freeze all
  obtain ⟨x,px⟩ := records_from_line line.1 all N deep
  have someMark : ∃ w, P w := ⟨x,(fixed.same N (Nat.le_refl _) x).mpr px⟩
  have tagged : ∀ j, j%c.groups=Price.next c i → ∃ w, Fiber c.asRow f P j w := by
    rw [← c.rowGroup] at fixed
    intro j fit
    exact PreTag.Fixed.allTags (r:=c.asRow) fixed (Orbit.tower (by omega)) someMark
      (by rwa [c.rowGroups])
  have hit := hit_of_table (d:=d) (fun k l => all k (by omega)) fixed tagged hb a.safe.protect fail
  exact a.cell.words hb cap fixed hit

namespace Price
namespace Estimates
variable (a : Estimates c L g)
include a

theorem bounds (miss : Miss c L g i) :
    6≤fee c L g i ∧ 2*fee c L g i≤b+3 ∧ fee c L g i+1≤b := by
  have := a.base
  have := a.floor
  have := a.top.low.2
  have := (spec a.lines i L).1
  have := miss.cap a.base a.top
  omega

theorem adjacent (fit : i<c.groups) (left : Miss c L g i) (right : Miss c L g (next c i))
    (gap : fee c L g (next c i)+2≤fee c L g i) :
    Physical.Pre.Fast b (fee c L g i) (c.Group (next c i)) := by
  have hb := a.base
  have l := left.first hb a.top a.lines
  have r := right.first hb a.top a.lines
  obtain ⟨_,_,source⟩ := a.localLine _ fit left l
  obtain ⟨_,_,target⟩ := a.localLine (next c i) (Nat.mod_lt _ c.positive) right r
  obtain ⟨_,_,cap⟩ := a.bounds left
  obtain ⟨low,upper,_⟩ := a.bounds right
  have words := target.words (by omega) (by omega) (by omega) r right
  have live := source.safe.live
  let f := fee c L g i-1
  have eq : fee c L g i=f+1 := by unfold f;omega
  have price : PreTrack.Price b (fee c L g (next c i)) f :=
    ⟨by omega,low,upper,by omega,by omega⟩
  rw [eq] at live ⊢
  exact Forward.fast price (by omega) words live

theorem facts (rates : PreInner.Rates b) : Facts c L g := by
  refine ⟨a.base,a.floor,a.top,a.lines,?_,fun _ => a.adjacent⟩
  intro i fit miss first
  obtain ⟨_,_,localLine⟩ := a.localLine i fit miss first
  have := a.bounds miss
  exact localLine.suffix a.base rates (by omega) (by omega) first miss

theorem slope (fit : i<c.groups) (left : Miss c L g i) (right : Miss c L g (next c i)) :
    fee c L g i≤fee c L g (next c i)+1 :=
  Nat.le_of_not_gt fun gap => left (a.adjacent fit left right gap)
end Estimates
end Price

end Classification.General.Radix

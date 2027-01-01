import Classification.General.RadixLap
import Classification.General.RadixTransfer
import Classification.General.PreMesh
import Classification.General.PreTrack

/-! A quadratic entry allowance suffices for projection at any radix. The smaller children pass only a linear carry to the next order. -/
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

def meshEntry (b k : Nat) := PreTerminal.entry b k k

def CellBound (b f : Nat) :=
  ∀ h≥meshExtra b+23, ∀ {l t : Nat} {x : Nat → Nat},
    l≤t → t≤b^h → x l≤meshEntry b (h+1) →
    ExactPortion b f l t x → x t<b^(h+1)+b^(h+1) ∧
    (t=b^h → x t≤b^(h+1)+(b-1)*(h+1)+f)

theorem CellBound.supply (cap : CellBound b f) (hb : 128≤b) (price : f≤b) (i : Nat) :
    PreFloor.Supply c.asRow (meshEntry b) i (meshExtra b+24) f := by
  refine ⟨hb,by omega,by exact Int.ofNat_le.mpr price,?_,?_,?_⟩
  · intro h _
    change (b-1)*(h+1)+(f:Int).toNat≤(h+1)*(b*(h+2)+1)
    have le := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
    have size := Nat.le_mul_of_pos_left (b*(h+2)+1) (by omega : 0<h+1)
    have eq : b*(h+2)=b*(h+1)+b := Nat.mul_succ b (h+1)
    omega
  · intro h fit
    rw [c.rowGroup]
    exact c.rotate_group (h:=h-1) (Nat.lt_of_lt_of_le c.meshLarge
      (Nat.pow_le_pow_right (by decide) (by omega))) i
  intro k deep l t x p le short _ small run _ _
  have := cap (k-1) (by omega) le short (by rwa [Nat.sub_add_cancel (by omega : 1≤k)]) run
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at this
  rw [Int.toNat_ofNat]
  exact this

theorem CellBound.words (cap : CellBound b f) (hb : 128≤b) (price : f≤b)
    (fixed : Fixed b f (c.Group i) K U N P)
    (hit : ∃ w, P w ∧ w.miss=0) : PreMesh.Words b f (c.Group i) := by
  obtain ⟨H,space⟩ := PreMesh.fits (by omega : 2≤b) K
  let n := meshExtra b+24
  let k := H+N+K+n
  obtain ⟨w,listed,zero⟩ := hit
  obtain ⟨_,lo,hi,x,p,init,path,allowed,tag,mark⟩ :=
    (fixed.same k (by unfold k;omega) w).mp listed
  have clock := mark.clock
  have high := mark.value
  have small := space k (by unfold k;omega)
  have width : PreTerminal.entry b K k≤meshEntry b k :=
    Nat.mul_le_mul_right _ (by unfold k;omega : K+1≤k+1)
  have event : PreFloor.Hit c.asRow (meshEntry b) i k f p lo hi x :=
    ⟨mark.ord,(by omega : hi≤b^k),path,by rwa [c.rowGroup],tag,
     (by omega : x lo+9*b≤b^(k-1)),Nat.le_trans init width,mark.below,
     (by omega : b^(k+1)≤x hi)⟩
  have core := cap.supply (c:=c) hb price i
  have le : n≤k := by unfold k;omega
  have s : PreFloor.Stage c.asRow (meshEntry b) i n k f := ⟨core,le⟩
  obtain ⟨_,_,_,short,_,_⟩ := s.down (Nat.le_refl n) le event
  have floor : PreFloor.Stage c.asRow (meshEntry b) i n n f := ⟨core,Nat.le_refl _⟩
  intro y ok
  have input := short.ok
  rw [c.rowGroup] at input
  obtain ⟨l,low,small,matchTag⟩ := Orbit.last_cells input ok
  obtain ⟨u,v,z,order,after,stop,start,run,_,phase,under,live⟩ :=
    floor.suffix short low (by omega : l<b)
  rw [Int.toNat_ofNat] at start
  exact ⟨l,u,v,z,low,small,order,after,stop,start,run,
    PreMesh.retag (b:=b) phase matchTag,under,live⟩

theorem track (price : PreTrack.Price b f g) (words : PreMesh.Words b f (c.Group i)) :
    ∃ H, ∀ n≥H, PreFourth.Lower b g (c.Group i) n :=
  ⟨5*PreTrack.reserve b+26,fun _ hn => PreTrack.result price words (c.meshRotate i) hn⟩

end Classification.General.Radix

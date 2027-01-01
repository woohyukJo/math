import Classification.General.RadixMarks
import Classification.General.PreFast

/-! From stabilization to fast passage on an arbitrary cycle. Only the chosen lower principle for large launches and the affine family remain inputs here. -/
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

theorem SafeFrom.live {allow : Int → Prop} (safe : SafeFrom b f allow) :
    PreFast.Live b f allow := by
  obtain ⟨B,follow⟩ := safe
  refine ⟨B,?_⟩
  intro p lo v short ok big norm
  let z := PreSurvive.prolong b lo f (fun _ => ↑v)
  have start : z lo=↑v := PreSurvive.agree (Nat.le_refl _)
  have step (j : Nat) (l : lo≤j) : z (j+1)=Chart.positive b f j (z j).toNat := by
    unfold z
    rw [PreSurvive.prolong,if_neg (by omega)]
  have pos := follow (x:=z) short ok (by rwa [start]) (by omega) (fun j l _ => step j l)
  refine ⟨fun t => (z t).toNat,by change (z lo).toNat=v;rw [start,Int.toNat_ofNat],?_,?_⟩
  · intro t l
    rw [Int.toNat_of_nonneg (pos _ (by omega)),step t l]
  rw [Int.toNat_of_nonneg (pos _ (Nat.le_refl _)),start]
  exact norm

/-- Only the minimum floor is used by FastRecords. -/
def atFloor (b : Nat) (d : Int) : Requests.Data := {atPrice b d with floor := [d]}

theorem Marks.records (z : Marks c i f d K U N P) (hit : ∃ w, P w ∧ w.miss=0) :
    Physical.Pre.FastRecords c.asRow (atFloor b d) (Price.next c i) f K U N P := by
  obtain ⟨stage,fixed,single,other,tags⟩ := z
  rw [← c.rowGroup] at stage fixed
  refine ⟨?_,fixed,single,other,hit,fun j h => tags _ (by rwa [c.rowGroups] at h)⟩
  have eq : (atFloor b d).floorMin=d := by simp [atFloor,Requests.Data.floorMin,List.min?]
  rw [eq];exact stage

theorem Marks.fast (z : Marks c i f d K U N P) (hb : 128≤b)
    (hit : ∃ w, P w ∧ w.miss=0) (safe : SafeFrom b f (c.Group (Price.next c i)))
    (law : PreFast.Families b f (c.Group (Price.next c i))) :
    Physical.Pre.Fast b f (c.Group (Price.next c i)) := by
  have data := z.records hit
  have live := safe.live
  rw [← c.rowGroup] at law live ⊢
  exact PreFast.ready_of_live hb live data
    (PreFast.ready_from (Orbit.tower (c:=c) (by omega)) hb data live law)

theorem table_merges (hb : 128≤b) (span : 5*((f:Int)-d)≤3*(b:Int)) (cap : f+1≤b)
    (peak : LinearPeak b d K (c.Group (Price.next c i)))
    (line : Price.First c (Price.next c i) f)
    (table : PreNext.Table c.asRow (Price.next c i) (f+1) T W M P)
    (lower : ∃ H, ∀ n≥H, PreFourth.Lower b (f+1) (c.Group (Price.next c i)) n) :
    ∃ H, ∀ k≥H, PreFast.Merges b (f+1) (c.Group (Price.next c i)) k := by
  have price := line.2
  rw [← c.rowGroup] at peak price lower ⊢
  exact PreFast.ordinary_from (Orbit.tower (c:=c) (by omega)) hb span cap peak price table lower

end Classification.General.Radix

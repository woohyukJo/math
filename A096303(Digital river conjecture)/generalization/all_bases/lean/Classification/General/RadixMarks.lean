import Classification.General.RadixProtect

/-! At the first fast line, either all preceding phases have zero leads, or one stabilized mark is enough per tag. A failed launch forces a hit in the latter table. -/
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

structure Marks (c : Orbit b) (i f : Nat) (d : Int) (K U N : Nat) (P : Mark → Prop) : Prop where
  stages : ∀ k≥N, Stage b f d (c.Group (Price.next c i)) K U k
  fixed : Fixed b f (c.Group (Price.next c i)) K U N P
  single : Single b f P
  other : ∃ w, P w ∧ ¬PreTag.Zero w
  tags : ∀ j, j%c.groups=Price.next c i → ∃ w, Fiber c.asRow f P j w

theorem hit_of_table (stages : ∀ k≥N, Stage b f d (c.Group (Price.next c i)) K U k)
    (fixed : Fixed b f (c.Group (Price.next c i)) K U N P)
    (tags : ∀ j, j%c.groups=Price.next c i → ∃ w, Fiber c.asRow f P j w)
    (hb : 128≤b)
    (live : Protect b f (c.Group (Price.next c i)))
    (fail : ¬ Physical.Pre.Fast b f (c.Group (Price.next c i))) :
    ∃ w, P w ∧ w.miss=0 := by
  apply Classical.byContradiction;intro none
  have misses (w : Mark) (h : P w) : 0<w.miss :=
    Nat.pos_of_ne_zero (fun eq => none ⟨w,h,eq⟩)
  obtain ⟨M,run⟩ := live
  apply fail
  refine ⟨N,M+PreTag.H b N,?_⟩
  intro h late j _ lt p x allowed norm large steps
  let t := (j+1)*b^h
  let y := PreSurvive.prolong b t f x
  have follow (k : Nat) (pos : 0≤y k) : y (k+1)=Chart.positive b f k (y k).toNat := by
    unfold y
    rw [PreSurvive.prolong]
    split
    · rename_i l
      unfold y at pos
      rw [PreSurvive.agree (Nat.le_of_lt l)] at pos ⊢
      exact steps k l pos
    rfl
  have safe := run (x:=y) allowed norm (by change (M:Int)≤x 0;omega) follow
  have ordinary (u : Nat) := PreSurvive.ordinary (hi:=u) (x:=y) (lo:=0) (g:=f)
    (by omega : 2≤b) norm (fun k _ _ => follow k) (fun n _ _ => safe n)
  have fullRun : PreMiss.Run b f (fun t => (y t).toNat) p :=
    ⟨fun {lo hi} => (ordinary hi).1.restrict (Nat.zero_le lo) (Nat.le_refl hi),
     fun {lo hi} => (ordinary hi).2.restrict (Nat.zero_le lo) (Nat.le_refl hi)⟩
  rw [← c.rowGroup] at stages fixed allowed
  have start : PreTag.H b N≤(y 0).toNat := by change PreTag.H b N≤(x 0).toNat;omega
  have result : j*b^(h+1)≤(y t).toNat :=
    PreMiss.passage (r:=c.asRow) hb stages fixed (fun j eq => tags j (by rwa [c.rowGroups] at eq))
      misses fullRun allowed start late lt
  have same : ↑(y t).toNat=x t :=
    (Int.toNat_of_nonneg (safe t)).trans (PreSurvive.agree (Nat.le_refl _))
  exact ⟨t,Nat.le_refl _,by omega⟩

theorem Marks.hit (z : Marks c i f d K U N P) (hb : 128≤b)
    (live : Protect b f (c.Group (Price.next c i)))
    (fail : ¬ Physical.Pre.Fast b f (c.Group (Price.next c i))) :
    ∃ w, P w ∧ w.miss=0 :=
  hit_of_table z.stages z.fixed z.tags hb live fail

theorem first_tables (hb : 128≤b) (span : 25*((f:Int)-d)≤17*(b:Int))
    (low : d≤↑f) (pos : 1≤f) (cap : f≤b)
    (peak : LinearPeak b d K (c.Group (Price.next c i)))
    (line : Price.First c (Price.next c i) f)
    (delay : PreTerminal.Delay b f (c.Group (Price.next c i))) :
    FullLast c i f ∨ ∃ U N P, Marks c i f d K U N P := by
  obtain ⟨U,H,all⟩ := PreTerminal.stages hb span low (by omega) (by omega)
    (fun _ le => c.rotates (Price.next c i) le) peak line.2 delay
  have record := line.1
  rw [← c.rowGroup] at all record
  rcases PreTag.dichotomy (a:=f) (Orbit.tower (c:=c) (by omega)) record all with
    found | ⟨N,deep,P,fixed,thin,other,tags⟩
  · exact .inl (full_of_row found)
  rw [c.rowGroup] at all fixed
  exact .inr ⟨U,N,P,fun k l => all k (by omega),fixed,thin,other,
    fun j eq => tags j (by rwa [c.rowGroups])⟩

end Classification.General.Radix

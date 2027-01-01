import Classification.General.PreBounds

/-!
Turn the two observation inequalities into a height-independent
location estimate on each group, then on the whole timing row.
No restriction is placed on earlier holds in the physical block.
-/
namespace Classification.General.Physical.Pre
open FiniteEntrance Matched SiteTiming OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i h j T K k e x Y m : Nat}

def Located (r : Obstruction.Row) (D : Requests.Data) (h i : Nat) :=
  ∀ j T, 3 ≤ j → j ≤ r.J → j*r.b^(h-1) < T → T ≤ time r D j i*r.b^(h-1)+h^3 →
    Approach r D h j i T → ∃ q, j ≤ q ∧ q < r.b ∧ Inside r D h j q T

theorem Estimates.locate (data : Estimates r D i K)
    (hr : r ∈ Obstruction.rows) (cov : Requests.Covered r D) (hb : 128 ≤ r.b)
    (pass : Pass r D i)
    (finish : ∃ L, ∀ k ≥ L, Ends r.b (fastAt r D i) (Group r i) k) :
    ∃ H, ∀ h ≥ H, Located r D h i := by
  obtain ⟨L,ends⟩ := finish
  obtain ⟨U,initial⟩ := Fast.short pass hb
  obtain ⟨V,test⟩ := PreObserve.exclude hb data.span (Int.ofNat_le.mpr data.high)
    (fun _ hk => rotates_group hr hk i) data.peak data.price
  obtain ⟨R,grow⟩ := affine_pow (by omega : 2 ≤ r.b) (20*r.b) (20*r.b)
  obtain ⟨W,width⟩ := cubic_small (by omega : 2 ≤ r.b) r.b
  refine ⟨L+U+V+R+W+10+D.C.natAbs+r.b,?_⟩
  intro h large j T hj top past byEnd path
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ h by omega)
  obtain ⟨lo,τ,w,f,p,run,ok,phase,init⟩ := path
  have bound := run.clock
  have size : (k+2)^3 < r.b^(k+2-1) := by
    have high : r.b*((k+2)^3+1) ≤ r.b^(k+2) := width (k+2) (by omega)
    rw [Nat.pow_succ' (n:=k+1)] at high
    exact Nat.le_of_mul_le_mul_left high (by omega)
  obtain ⟨q,first,fit,left,right,floor,up⟩ := leading hr cov size past byEnd
    (by omega : T < r.b^(k+2)) (by omega)
  have room : 20*(r.b*(k+2)) ≤ r.b^(k+1) := by
    have big := grow (k+1) (by omega)
    rw [← Nat.mul_assoc,Nat.mul_succ (20*r.b)]
    omega
  have := row_preceding hr
  have cost := Int.le_natAbs (a:=D.C)
  have fee : (D.C+j).toNat ≤ k+2 := by omega
  have speed := data.gap
  have span := data.span
  have safe : PreObserve.Safe r.b (fastAt r D i) D.floorMin (D.C+j-q) (Group r i) k := by
    intro J lo hi f p
    exact test k (by omega) floor (by omega)
  exact ⟨q,first,fit,two_cuts hb (rotates_group hr (by omega : 8 ≤ k+1) i)
    (initial _ (by omega)) (ends _ (by omega)) room fee run ok phase init
    (by omega) fit left right floor (by omega) (by omega) safe⟩

def Clocks (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, Pass r D i → ∃ L, ∀ k ≥ L, Ends r.b (fastAt r D i) (Group r i) k

theorem Clocks.located (clocks : Clocks r D) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) :
    ∃ H, ∀ h ≥ H, ∀ i < r.groups, Pass r D i → Located r D h i := by
  have each (i : Fin r.groups) : ∃ H, ∀ h ≥ H, Pass r D i.val → Located r D h i.val := by
    by_cases pass : Pass r D i.val
    · obtain ⟨_,es⟩ := estimates mem hb peaks speed i.isLt
      obtain ⟨H,done⟩ := es.locate (List.of_mem_zip mem).1 (Requests.record_covered mem)
        hb pass (clocks i.val i.isLt pass)
      exact ⟨H,fun h hh _ => done h hh⟩
    exact ⟨0,fun _ _ hp => False.elim (pass hp)⟩
  obtain ⟨H,cut⟩ := fin_bound (fun i => Classical.choose (each i))
  exact ⟨H,fun h hh i hi => Classical.choose_spec (each ⟨i,hi⟩) h
    (Nat.le_trans (cut _) hh)⟩

abbrev FreeHeight (r : Obstruction.Row) (D : Requests.Data) : PathTest :=
  fun _ _ _ h _ => Release r D h

theorem Clocks.reduce (clocks : Clocks r D) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (heights : Places r D e m (FreeHeight r D)) : Places r D e m (Selected r D e) := by
  obtain ⟨H,valid⟩ := clocks.located mem hb peaks speed
  have hr := (List.of_mem_zip mem).1
  apply heights.transfer (by omega)
  refine ⟨0,?_⟩
  intro N _ x k d _ phase _
  refine ⟨H+D.C.natAbs+r.b,?_⟩
  intro h Y hh edge release
  refine ⟨?_,release⟩
  intro j s i t u hj hi pass last tag low high E
  have path := approach hr edge (by omega) phase E last.1 tag
  have lo := low t u E
  rw [beta,if_neg (by omega : j ≠ 2)] at lo
  exact valid h (by omega) i (tag.lt hr) pass j _ hj hi lo (high t u E) path

end Classification.General.Physical.Pre

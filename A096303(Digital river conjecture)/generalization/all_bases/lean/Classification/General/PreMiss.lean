import Classification.General.PreMissStart
import Classification.General.PreSurvive

/-! If all marks of the first-speed list are misses, every large
clock-zero launch passes. A launch determines its own first aligned
order. One can climb from it, then apply descent at any requested
high deadline, including those below the first aligned order. -/
namespace Classification.General.PreMiss
open PreTerminal PreTag Matched WideTrack LinePortion

variable {r : Obstruction.Row} {D : Requests.Data} {i a L U N h j t : Nat} {d p : Int}
    {P : Mark → Prop} {x : Nat → Int} {f : Nat → Nat}

theorem passage (hb : 128 ≤ r.b) (all : ∀ k ≥ N, Stage r.b a d (Group r i) L U k)
    (fixed : Fixed r.b a (Group r i) L U N P)
    (tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c)
    (misses : ∀ c, P c → 0 < c.miss)
    (run : Run r.b a f p) (allowed : Group r i p) (large : H r.b N ≤ f 0)
    (late : N ≤ h) (lt : j < r.b) :
    j*r.b^(h+1) ≤ f ((j+1)*r.b^h) := by
  obtain ⟨k,hk,seen⟩ := beginAt hb (all N (Nat.le_refl _)).large fixed tags misses run allowed large
  have high := climb (by omega : 2 ≤ r.b) fixed misses run hk seen (Nat.le_max_left k h)
  exact deadline all run allowed late (Nat.le_max_right k h) high lt

/-- Extend a prescribed finite path at a covered price. The
continuation changes no output through the given deadline. -/
theorem extend (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (price : D.C ≤ ↑a) (cap : a ≤ r.b) (allowed : Group r i p)
    (norm : Chart.Normal r.b a ⟨0,x 0⟩ p) (large : (buffer r.b:Int) ≤ x 0)
    (steps : ∀ j, j < t → 0 ≤ x j → x (j+1) = Chart.positive r.b a j (x j).toNat) :
    ∃ f, Run r.b a f p ∧ ∀ j ≤ t, (f j:Int)=x j := by
  let z := PreSurvive.prolong r.b t a x
  have follow : ∀ j, 0 ≤ z j → z (j+1)=Chart.positive r.b a j (z j).toNat := by
    intro j pos
    unfold z
    rw [PreSurvive.prolong]
    split
    · rename_i lt
      unfold z at pos
      rw [PreSurvive.agree (Nat.le_of_lt lt)] at pos ⊢
      exact steps j lt pos
    rfl
  have live (u : Nat) := PreSurvive.covered (hi:=u) (x:=z) (lo:=0) tests mem hb price
    (by omega) allowed (Nat.zero_le _) large norm (fun j _ _ => follow j)
  have ordinary (u : Nat) := PreSurvive.ordinary (hi:=u) (x:=z) (lo:=0) (g:=a)
    (by omega : 2 ≤ r.b) norm (fun j _ _ => follow j) (live u)
  refine ⟨fun j => (z j).toNat,⟨fun {lo hi} => (ordinary hi).1.restrict
    (Nat.zero_le lo) (Nat.le_refl hi),fun {lo hi} => (ordinary hi).2.restrict
      (Nat.zero_le lo) (Nat.le_refl hi)⟩,?_⟩
  intro j hj
  exact (Int.toNat_of_nonneg (live t j (Nat.zero_le _) hj)).trans (PreSurvive.agree hj)

theorem fast (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (price : D.C ≤ ↑a)
    (all : ∀ k ≥ N, Stage r.b a d (Group r i) L U k)
    (fixed : Fixed r.b a (Group r i) L U N P)
    (tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c)
    (misses : ∀ c, P c → 0 < c.miss) : Physical.Pre.Fast r.b a (Group r i) := by
  refine ⟨N,buffer r.b+H r.b N,?_⟩
  intro h late j _ lt p x allowed norm large steps
  have cap := (all N (Nat.le_refl _)).price
  obtain ⟨f,run,same⟩ := extend tests mem hb price (by omega) allowed norm (by omega) steps
  have := same 0 (Nat.zero_le _)
  have high := passage hb all fixed tags misses run allowed (by omega) late lt
  exact ⟨_,Nat.le_refl _,by rw [← same _ (Nat.le_refl _)]; omega⟩

/-- A failed passage therefore supplies a hit unless the first
inverse list is already available. -/
theorem hit (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (price : D.C ≤ ↑a)
    (all : ∀ k ≥ N, Stage r.b a d (Group r i) L U k)
    (fixed : Fixed r.b a (Group r i) L U N P)
    (tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c)
    (fail : ¬ Physical.Pre.Fast r.b a (Group r i)) : ∃ c, P c ∧ c.miss=0 := by
  apply Classical.byContradiction
  intro none
  apply fail
  exact fast tests mem hb price all fixed tags
    (fun c pc => Nat.pos_of_ne_zero (fun eq => none ⟨c,pc,eq⟩))

theorem firstLine (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (price : D.C ≤ ↑a)
    (span : 5*((a:Int)-d) ≤ 3*(r.b:Int)) (low : d ≤ ↑a) (cost : 1 ≤ a)
    (cap : a ≤ r.b) (peak : LinearPeak r.b d L (Group r i))
    (first : Physical.Pre.First r i a) (fail : ¬ Physical.Pre.Fast r.b a (Group r i)) :
    Physical.Pre.LastList r i a ∨
    ∃ U N P, (∀ k ≥ N, Stage r.b a d (Group r i) L U k) ∧
      Fixed r.b a (Group r i) L U N P ∧ Single r.b a P ∧
      (∃ c, P c ∧ ¬ Zero c) ∧ (∃ c, P c ∧ c.miss=0) ∧
      ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c := by
  rcases PreTag.firstLine (List.of_mem_zip mem).1 hb span low cost cap peak first.1 first.2 with
    done | ⟨U,N,P,all,fixed,one,other,tags⟩
  · exact Or.inl done
  exact Or.inr ⟨U,N,P,all,fixed,one,other,hit tests mem hb price all fixed tags fail,tags⟩

end Classification.General.PreMiss

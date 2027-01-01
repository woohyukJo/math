import Classification.General.PreNextProject

/-! Exact stabilization of the signed table. Projection of the
last cell gives inclusion without a size condition on a miss.
The penultimate projection provides each mark with a predecessor. -/
namespace Classification.General.PreNext
open PreTerminal (Mark Event Link Cover successors)
open PreTag (Permutes no_collision)

variable {b a k N T W t : Nat} {p : Int} {x : Nat → Int}
    {P : Mark → Prop} {allow : Int → Prop} {c : Mark}

def At (b k : Nat) (x : Nat → Int) (t : Nat) (c : Mark) :=
  Event (b^k) (b^(k+1)) 0 t (nat x) c

theorem at_le (e : At b k x t c) : t ≤ b^k := by have := e.clock; omega

theorem before (e : At b k x t c) (j : Nat) (lt : j < t) :
    x j < ↑(b^(k+1):Nat) := by
  have := e.below j (Nat.zero_le _) lt
  unfold nat at this
  omega

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem details (run : Launch b a k p x) (ok : allow p) (e : At b k x t c) :
    0 ≤ x t ∧ c.lead ≤ b^k ∧ c.gain ≤ entry k ∧ c.miss ≤ entry k := by
  have clock := e.clock
  have state := e.value
  have stop := at_le e
  unfold nat at state
  have size := s.sizes
  have input := run.high
  rcases e.kind with hit|miss
  · have steps : Run b (k+1) a t x :=
      fun j lt => run.steps j (by omega)
    have := s.hit (by omega) (by omega) ok run.normal steps stop (before e) (by omega)
    omega
  have time : t=b^k := by omega
  subst t
  have lower := s.lower (m:=k+1) (Or.inl rfl) ok run.normal run.low
    (by omega) run.steps (before e)
  rw [Nat.add_sub_cancel] at lower
  omega

theorem finite : ∃ xs, Cover (Record b a allow) k xs := by
  let marks := (List.range (b^k+1)).flatMap fun t => (List.range (entry k+1)).flatMap fun u =>
    (List.range (entry k+1)).map fun d => Mark.mk t u d
  refine ⟨marks,?_⟩
  rintro c ⟨p,x,t,ok,run,e⟩
  obtain ⟨_,time,hi,lo⟩ := s.details run ok e
  exact List.mem_flatMap.mpr ⟨c.lead,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c.gain,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c.miss,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem nonempty (ok : allow p) : ∃ c, Record b a allow k c := by
  let v := (p-a+1)%↑(b-1)
  have base := s.base
  have lim := s.room
  have lower : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have upper : v < ↑(b-1:Nat) := Int.emod_lt_of_pos _ (by omega)
  let z := fun _ : Nat => v
  have start : Chart.Normal b a ⟨0,v⟩ p := by
    simp only [Chart.Normal,Chart.phase,Int.pow_zero,Int.one_mul,Int.ofNat_zero,Int.sub_zero]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show v+a-1-p=v-(p-a+1) by omega,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_emod _ _
  have init : Run b (k+1) a 0 z := by intro t ht; omega
  let x := extend b (k+1) a 0 z
  have run : Launch b a k p x :=
    ⟨start,by change _ ≤ 2*v; omega,by change v ≤ _; omega,init.extend _⟩
  obtain ⟨t,c,_,e⟩ := PreTerminal.first (x:=nat x) (T:=b^k) (Y:=b^(k+1)) (D:=b^(k+1))
    (Nat.zero_le _) (Nat.le_add_left _ _)
  exact ⟨c,p,x,t,ok,run,e⟩

end Stage

structure Fixed (b a : Nat) (allow : Int → Prop) (N : Nat) (P : Mark → Prop) : Prop where
  same : ∀ k ≥ N, ∀ c, P c ↔ Record b a allow k c
  turn : ∀ k ≥ N, Permutes b a k P

theorem freeze (all : ∀ k ≥ N, Stage b a allow T W k) :
    ∃ H ≥ N, ∃ P, Fixed b a allow H P := by
  let Q := Record b a allow
  let equal := fun k c y => c=y ∧ Q (k+1) y
  obtain ⟨H,large,keep⟩ := successors (P:=Q) (M:=fun _ _ => True) (R:=equal)
    (all N (Nat.le_refl _)).finite (fun _ _ _ _ _ l r => l.1.symm.trans r.1)
    (fun k hk y py => ⟨y,(all k hk).down py,trivial,rfl,py⟩)
    (fun k hk _ py _ => (all k hk).down py)
  have same (k : Nat) (hk : H ≤ k) (x : Mark) : Q H x ↔ Q k x := by
    obtain ⟨j,rfl⟩ := Nat.le.dest hk
    clear hk
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      refine ih.trans ⟨?_,fun py => (all (H+j) (by omega)).down py⟩
      intro px
      obtain ⟨y,_,eq,more⟩ := keep (H+j) (by omega) x px
      rwa [eq]
  refine ⟨H,large,Q H,same,?_⟩
  intro k hk
  have onto (y : Mark) (py : Q H y) : ∃ x, Q H x ∧ Link b a k x y := by
    obtain ⟨x,px,e⟩ := (all k (by omega)).prev ((same (k+1) (by omega) y).mp py)
    exact ⟨x,(same k hk x).mpr px,e⟩
  obtain ⟨xs,cover⟩ := (all H large).finite
  have finite : ∃ xs, Cover (fun _ => Q H) 0 xs := ⟨xs,cover⟩
  have edge (n : Nat) (_ : 0 ≤ n) (y : Mark) (py : Q H y) :
      ∃ x, Q H x ∧ True ∧ Link b a k x y := by
    obtain ⟨x,q,e⟩ := onto y py
    exact ⟨x,q,trivial,e⟩
  obtain ⟨J,_,next⟩ := successors (M:=fun _ _ => True) (R:=fun _ => Link b a k)
    finite (fun _ _ _ _ _ => PreTerminal.Link.unique) edge (fun _ _ _ py _ => py)
  exact ⟨next J (Nat.le_refl _),onto,fun {_ _ _} => no_collision (R:=Link b a k) finite
    (fun _ _ _ => PreTerminal.Link.unique) onto⟩

end Classification.General.PreNext

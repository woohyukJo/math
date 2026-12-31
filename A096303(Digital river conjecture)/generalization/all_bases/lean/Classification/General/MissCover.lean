import Init

/-!
Eliminate bounded windows of possible exceptional integer deficits.
No uniqueness of the initial phase or of a preceding path is needed.
Only the next deficit at a fixed order must be determined by the
preceding one. The sets themselves need not be decidable.
-/
namespace Classification.General.CutGap

private theorem least {P : Nat → Prop} {k : Nat} (some : P k) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ l < k, P l
    · obtain ⟨l,lt,ok⟩ := smaller
      exact ih l lt ok
    exact ⟨k,some,fun j hj => Nat.le_of_not_gt (fun lt => smaller ⟨j,lt,hj⟩)⟩

def Covers (bad : Nat → Nat → Prop) (n : Nat) (xs : List Nat) : Prop :=
  ∀ x, bad n x → x ∈ xs

/-- At each transition, all new values have predecessors below M n.
Among values at the new order those below M (n+1) are inherited
unchanged. The lower bound on exceptional values tends to infinity. -/
theorem disappear {bad : Nat → Nat → Prop} {M : Nat → Nat} {N : Nat}
    (finite : ∃ xs, Covers bad N xs)
    (escape : ∀ n ≥ N, ∀ x, bad n x → n ≤ x)
    (step : ∀ n ≥ N, ∃ f : Nat → Nat, ∀ y, bad (n+1) y →
      ∃ x, bad n x ∧ x ≤ M n ∧ f x = y)
    (inheritance : ∀ n ≥ N, ∀ y, bad (n+1) y → y ≤ M (n+1) → bad n y) :
    ∃ H ≥ N, ∀ n ≥ H, ∀ x, ¬ bad n x := by
  let can := fun k => ∃ n ≥ N, ∃ xs : List Nat, xs.length = k ∧ Covers bad n xs
  obtain ⟨init,cover⟩ := finite
  obtain ⟨k,⟨a,ha,ys,size,base⟩,minimum⟩ :=
    least (show can init.length from ⟨N,Nat.le_refl _,init,rfl,cover⟩)
  have move (n : Nat) (hn : N ≤ n) (xs : List Nat) (len : xs.length = k)
      (all : Covers bad n xs) :
      (∀ x, bad n x → x ≤ M n) ∧
      ∃ zs : List Nat, zs.length = k ∧ Covers bad (n+1) zs := by
    obtain ⟨f,forward⟩ := step n hn
    let keep := fun x => decide (x ≤ M n)
    let zs := (xs.filter keep).map f
    have next : Covers bad (n+1) zs := by
      intro y hy
      obtain ⟨x,hx,low,eq⟩ := forward y hy
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨all x hx,decide_eq_true low⟩,eq⟩
    have lo := minimum zs.length ⟨n+1,by omega,zs,rfl,next⟩
    have sub : (xs.filter keep).Sublist xs := List.filter_sublist
    have eq : (xs.filter keep).length = xs.length := by
      have := sub.length_le
      simp only [zs,List.length_map] at lo
      omega
    have full := List.filter_eq_self.mp (sub.eq_of_length eq)
    exact ⟨fun x hx => of_decide_eq_true (full x (all x hx)),
      zs,by simp only [zs,List.length_map,eq,len],next⟩
  have stable (n : Nat) (hn : a ≤ n) :
      ∃ xs : List Nat, xs.length = k ∧ Covers bad n xs := by
    obtain ⟨r,rfl⟩ := Nat.le.dest hn
    clear hn
    induction r with
    | zero => exact ⟨ys,size,base⟩
    | succ r ih =>
      obtain ⟨xs,len,all⟩ := ih
      exact (move (a+r) (by omega) xs len all).2
  have within (n : Nat) (hn : a ≤ n) : ∀ x, bad n x → x ≤ M n := by
    obtain ⟨xs,len,all⟩ := stable n hn
    exact (move n (by omega) xs len all).1
  have bounded (n : Nat) (hn : a ≤ n) (x : Nat) (hx : bad n x) : x ≤ M a := by
    obtain ⟨r,rfl⟩ := Nat.le.dest hn
    clear hn
    induction r with
    | zero => exact within a (Nat.le_refl _) x hx
    | succ r ih =>
      exact ih (inheritance (a+r) (by omega) x hx (within _ (by omega) x hx))
  refine ⟨a+M a+1,by omega,?_⟩
  intro n hn x hx
  have := bounded n (by omega) x hx
  have := escape n (by omega) x hx
  omega

end Classification.General.CutGap

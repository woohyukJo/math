import Classification.General.FreeTrace

/-! Before choosing either upper multiplier, assign each item to its row.
We work backwards for the reserve on the already assigned low digits and
forwards for the offsets that have yet to receive a jump. -/
namespace Classification.General

variable {b m M n K j l : Nat} {k x y : Fin M → Nat} {s : List (Fin M)}

private def reserve (b j : Nat) : Nat :=
  if b ∣ j-1 then 2 else if b ∣ j then 1 else 0

private theorem reserve_two (b j : Nat) : reserve b j ≤ 2 := by
  unfold reserve
  split <;> (try split) <;> omega

private theorem reserve_decreases (hb : 3 ≤ b) (hj : 2 ≤ j)
    (h : b ∣ j ∨ b ∣ j-1) : reserve b (j-1)+1 ≤ reserve b j := by
  have hd (r : Nat) (hr : 0 < r) (d : b ∣ r) : ¬ b ∣ r-1 := by
    intro e
    have := Nat.dvd_sub d e
    rw [show r-(r-1) = 1 by omega] at this
    have := Nat.eq_one_of_dvd_one this
    omega
  unfold reserve
  rcases h with h | h
  · have no := hd j (by omega) h
    have h2 : ¬ b ∣ j-1-1 := by
      intro p
      have u := Nat.dvd_sub h p
      rw [show j-(j-1-1) = 2 by omega] at u
      have := Nat.le_of_dvd (by decide : 0 < 2) u
      omega
    simp [h2, no, h]
  · simp [hd _ (by omega) h, h]

private theorem smallest {α : Type} (x : α → Nat) {l : List α} (h : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, x i ≤ x j := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      simp
    obtain ⟨i,hi,min⟩ := ih e
    by_cases h : x a ≤ x i
    · refine ⟨a, by simp, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      exact Nat.le_trans h (min j hj)
    · refine ⟨i, by simp [hi], ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      exact min j hj

private def doneAt (b n K j l : Nat) (s : List (Fin M)) (k x : Fin M → Nat) : Prop :=
  ∃ B, ∀ y : Fin M → Nat, (∀ i, B ≤ y i) →
    ∃ (out : Fin M → Nat) (L : Nat), ∀ L' ≥ L, ∀ C v W,
      Layout b n K L' C v W →
      FreeTrace b j l (encoded v W (n-j) s k x y)
        (fun i => k i*W + (n-l)*v + out i)

private def normal (b r : Nat) (y : Fin M → Nat) (i : Fin M) :=
  step b 0 (y i) + digits b (r*(b-1))

private theorem compatible_normal (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : m%2=1)
    (compat : Compatible m s k x) : Compatible m s k (fun i => step b 0 (x i)) :=
  fun i hi j hj eq => compat i hi j hj (cancel_F hb hd hm eq)

private theorem ordinary_step (hj : 0 < j) (hn : j ≤ n)
    (hk : ∀ i, 0 < k i ∧ k i ≤ K)
    (ih : doneAt b n K (j-1) l s k (fun i => step b 0 (x i))) :
    doneAt b n K j l s k x := by
  obtain ⟨B, next⟩ := ih
  refine ⟨B, ?_⟩
  intro y hy
  have keep (i) : B ≤ normal b (n-j) y i := by
    have := hy i
    unfold normal step
    omega
  obtain ⟨out, L, later⟩ := next (normal b (n-j) y) keep
  obtain ⟨r, high⟩ := fin_bound y
  refine ⟨out, L+r, ?_⟩
  intro bound H C v W pack
  apply FreeTrace.trans _ (later bound (by omega) C v W pack)
  apply FreeTrace.one (T:=0) hj (Int.dvd_zero _) (fun _ => rfl)
  intro i
  simp only [encoded, Int.add_zero]
  by_cases member : i ∈ s
  · simp [member]
  have low := high i
  rw [if_neg member, if_neg member, pack.assigned _ _ _ (hk i).1 (hk i).2
      (Nat.sub_le _ _) (by omega), show n-(j-1) = n-j+1 by omega]
  rfl

private def rest (b a : Nat) (x : Fin M → Nat) (s : List (Fin M)) :=
  s.filter fun i => decide (a < step b 0 (x i))

private def fresh (b a d : Nat) (x : Fin M → Nat) (i : Fin M) :=
  step b 0 (step b 0 (x i) - (a+1)) + 2*(d+1)

private theorem fresh_mod (hb : 2 ≤ b) (hd : m ∣ b-1)
    {a d : Nat} (he : d = a%(b-1)) (i : Fin M) (lt : a < step b 0 (x i)) :
    fresh b a d x i % m = 2 * step b 0 (x i) % m := by
  have h : (d+1)%m = (a+1)%m := by
    rw [he, ← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]
  unfold fresh
  rw [← Nat.mod_add_mod, lead_step_mod hb hd, Nat.mod_add_mod,
      ← Nat.mul_add, ← Nat.mul_mod_mod, ← Nat.add_mod_mod, h, Nat.add_mod_mod,
      Nat.sub_add_cancel lt, Nat.mul_mod_mod]

private theorem fresh_compatible (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : m%2=1)
    {a d : Nat} (he : d = a%(b-1)) (compat : Compatible m s k x) :
    Compatible m (rest b a x s) k (fresh b a d x) := by
  intro i hi j hj eq
  simp only [rest, List.mem_filter, decide_eq_true_eq] at hi hj
  rw [fresh_mod hb hd he i hi.2, fresh_mod hb hd he j hj.2] at eq
  apply compat i hi.1 j hj.1
  apply cancel_F hb hd hm
  apply odd_pow_two_cancel (t := 1) hm
  rwa [Nat.pow_one]

private def paid (b a d r B : Nat) (s : List (Fin M)) (y : Fin M → Nat) (i : Fin M) :=
  if i ∈ s then B+2*d
  else step b 0 (normal b r y i-(a+1)) + digits b ((r+1)*(b-1)) + 2*(d+1)

/-- Only a still unpaid minimum gets a new leading block. Previously
paid lows lose at most a+1 in the transaction. -/
private theorem jump_step (hb : 3 ≤ b) (hj : 2 ≤ j) (hn : j ≤ n)
    (hk : ∀ i, 0 < k i ∧ k i ≤ K)
    (free : ¬ b ∣ j) (prev : ¬ b ∣ j-1)
    {a d h : Nat} (he : d = a%(b-1)) (hh : 0 < h)
    (hmin : ∀ i ∈ s, a ≤ step b 0 (x i))
    (key : ∀ i ∈ s, step b 0 (x i) = a → k i = h)
    (ih : doneAt b n K (j-2) l (rest b a x s) k (fresh b a d x)) :
    doneAt b n K j l s k x := by
  obtain ⟨R, next⟩ := ih
  let B := (b-1)*R
  have large : R ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨R+(a+1), ?_⟩
  intro y hy
  have pay (i) : R ≤ paid b a d (n-j) B s y i := by
    have := hy i
    unfold paid
    split
    · omega
    unfold normal step
    omega
  obtain ⟨out,L,later⟩ := next _ pay
  obtain ⟨V,hi⟩ := fin_bound y
  obtain ⟨V',hi'⟩ := fin_bound (normal b (n-j) y)
  obtain ⟨V'',hi''⟩ := fin_bound (fun i => step b 0 (x i))
  refine ⟨out, L+V+V'+V'', ?_⟩
  intro bound H C v W pack
  apply FreeTrace.trans _ (later bound (by omega) C v W pack)
  have dv := Nat.dvd_mul_left_of_dvd pack.baseline (n-j+2)
  have dw := Nat.dvd_mul_left_of_dvd pack.multiple h
  obtain ⟨r,hr⟩ := Nat.dvd_add (Nat.dvd_add dw dv) (Nat.dvd_mul_right (b-1) R)
  change h*W+(n-j+2)*v+B = (b-1)*r at hr
  have room := pack.room r (by
    have := Nat.le_mul_of_pos_left W hh
    omega)
  rw [Nat.add_mul, Nat.add_mul] at room
  have room' : W < b^r := by omega
  refine FreeTrace.pair (by omega) hj free prev
    (r := r) (d := d) (a := a) (by rw [he]; exact Nat.mod_lt _ (by omega)) he ?_
  intro i
  have h1 : y i ≤ bound := Nat.le_trans (hi i) (by omega)
  have h2 : normal b (n-j) y i ≤ bound := Nat.le_trans (hi' i) (by omega)
  have h3 : step b 0 (x i) ≤ bound := Nat.le_trans (hi'' i) (by omega)
  have hl := pack.low
  have time : n-(j-2) = n-j+2 := by omega
  by_cases old : i ∈ s
  · have hh := hmin i old
    by_cases active : a < step b 0 (x i)
    · have hs : i ∈ rest b a x s := by simp [rest, old, active]
      right
      refine ⟨step b 0 (x i)-(a+1), by omega, ?_, ?_⟩
      · simp only [encoded, if_pos old]
        omega
      · simp only [encoded, if_pos hs, fresh]
    · have hxi : step b 0 (x i) = a := by omega
      have hs : i ∉ rest b a x s := by simp [rest, active]
      refine Or.inl ⟨by simp only [encoded, if_pos old, hxi], ?_⟩
      simp only [encoded, if_neg hs, paid, if_pos old, key i old hxi, time]
      rw [← Nat.add_assoc, hr]
  have hs : i ∉ rest b a x s := by simp [rest, old]
  let l0 := normal b (n-j) y i-(a+1)
  have l0high : l0 ≤ bound := Nat.le_trans (Nat.sub_le _ _) h2
  have hxi : step b 0 (y i) + digits b ((n-j)*(b-1)) = a+1+l0 := by
    have := hy i
    unfold l0 normal step
    omega
  have ht : n-j+1 ≤ n := by omega
  have upper : k i*W+(n-j+1)*v+l0 < b^r := by
    have top := Nat.mul_le_mul_right W (hk i).2
    have mid := Nat.mul_le_mul ht pack.mid
    omega
  right
  refine ⟨_,upper,?_,?_⟩
  · simp only [encoded, if_neg old]
    rw [pack.assigned _ _ _ (hk i).1 (hk i).2 (by omega) h1, hxi]
    omega
  · simp only [encoded, if_neg hs, paid, if_neg old, time]
    rw [pack.assigned _ _ _ (hk i).1 (hk i).2 ht l0high]
    change _ + (step b 0 l0 + _ + _) = _
    rw [show n-j+2 = n-j+1+1 by omega]
    omega

private theorem reduced_length {α : Type} (f : α → Bool) (t : List α) {i : α}
    (hi : i ∈ t) (hf : f i = false) : (t.filter f).length < t.length := by
  induction t with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.mem_cons.mp hi with eq | h
    · subst a
      simpa [List.filter, hf] using Nat.lt_succ_of_le (List.length_filter_le f t)
    · have := ih h
      rw [List.filter, List.length_cons]
      split
      · rw [List.length_cons]; omega
      omega

private theorem assign_with_reserve (hb : 3 ≤ b) (hd : m ∣ b-1) (hm : m%2=1)
    (hk : ∀ i, 0 < k i ∧ k i ≤ K)
    (compat : Compatible m s k x)
    (hl : l ≤ j) (hn : j ≤ n)
    (time : s ≠ [] → l + 4*s.length + reserve b j ≤ j) :
    doneAt b n K j l s k x := by
  induction j using Nat.strongRecOn generalizing s x with
  | ind j ih =>
    by_cases eq : l = j
    · have es : s = [] := by
        by_cases e : s = []
        · exact e
        have := List.length_pos_iff.mpr e
        have bound := time e
        omega
      subst j
      subst s
      refine ⟨0, fun y _ => ⟨y, 0, ?_⟩⟩
      intro L _ C v W _
      simpa [encoded] using
        FreeTrace.refl (fun i => k i*W+(n-l)*v+y i) b l
    by_cases use : s = [] ∨ b ∣ j ∨ b ∣ j-1
    · refine ordinary_step (by omega) hn hk (ih (j-1) (by omega)
        (compatible_normal (by omega : 2 ≤ b) hd hm compat) (by omega) (by omega) ?_)
      intro h
      have := List.length_pos_iff.mpr h
      have cost := time h
      have drop := reserve_decreases hb (show 2 ≤ j by omega) (use.resolve_left h)
      omega
    have non : s ≠ [] := fun e => use (.inl e)
    obtain ⟨i, hi, min⟩ := smallest (fun i => step b 0 (x i)) non
    let a := step b 0 (x i)
    have shorter : (rest b a x s).length < s.length := by
      unfold rest
      exact reduced_length _ _ hi (by simp [a])
    have key (t : Fin M) (ht : t ∈ s) (he : step b 0 (x t) = a) : k t = k i := by
      apply compat t ht i hi
      apply cancel_F (by omega : 2 ≤ b) hd hm
      rw [he]
    have spent := time non
    apply jump_step hb (by omega) hn hk (fun h => use (.inr (.inl h)))
      (fun h => use (.inr (.inr h))) (a:=a) rfl (hk i).1 min key
    apply ih (j-2) (by omega)
    · exact fresh_compatible (by omega) hd hm rfl compat
    · omega
    · omega
    intro _
    have := reserve_two b (j-2)
    omega

/-- Reserve four indices per member and a further two for the initial
alignment. The low outputs are chosen before C, v and W. -/
theorem assign_rows (hb : 3 ≤ b) (hd : m ∣ b-1) (hm : m%2=1)
    (hk : ∀ i, 0 < k i ∧ k i ≤ K)
    (compat : ∀ i j, x i % m = x j % m → k i = k j)
    (time : l + 4*M + 2 ≤ j) (hn : j ≤ n) :
    ∃ (out : Fin M → Nat) (L : Nat), ∀ L' ≥ L, ∀ C v W,
      Layout b n K L' C v W → FreeTrace b j l x
        (fun i => k i*W + (n-l)*v + out i) := by
  let s := List.ofFn (fun i : Fin M => i)
  have h : Compatible m s k x := fun i _ j _ => compat i j
  have lim := reserve_two b j
  have len : s.length = M := by simp [s]
  obtain ⟨B, ready⟩ := assign_with_reserve hb hd hm hk h
    (show l ≤ j by omega) hn (fun _ => by omega)
  obtain ⟨out,L,p⟩ := ready (fun _ => B) (fun _ => Nat.le_refl _)
  refine ⟨out,L,?_⟩
  intro bnd hL C v W pack
  have t := p bnd hL C v W pack
  have eq : encoded v W (n-j) s k x (fun _ => B) = x := by
    funext i
    exact if_pos (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rwa [eq] at t

end Classification.General

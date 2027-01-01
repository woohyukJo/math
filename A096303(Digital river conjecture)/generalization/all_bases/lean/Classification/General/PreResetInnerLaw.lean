import Classification.General.PreResetInnerWord

/-!
The four short words leave only boundedly many possibilities at
the fourth observation. Propagate each candidate to the required
terminal clock, allowing every admissible value of d.
-/
namespace Classification.General.PreResetInner

variable {b l h L M d j t g K s : Nat} {a : Int} {allow : Int → Prop}
    {z : Nat → Int} {xs : List Nat}

theorem Ready.join (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (z : Nat → Int) (hj : j < 3) :
    word b l h d (j+1) z 0 = word b l h d j z (b^l) := by
  rw [word,word,Nat.add_zero,r.next hd hj]

theorem Ready.observation (r : Ready b l h L M) : PreFourth.watch b l ≤ b^l := by
  have hb := r.base
  have := r.long
  have big := Nat.mul_le_mul_right (b^(l-1)) hb
  rw [← Nat.pow_succ',show (l-1).succ=l by omega] at big
  have pos := Nat.pow_pos (n := l-1) (by omega : 0 < b)
  unfold PreFourth.watch
  omega

theorem Ready.capture (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (src : PreShort.Input b g K a allow) (path : Trace b h g d M allow z)
    (short : PreFourth.Short b l g allow xs) :
    word b l h d 3 z (PreFourth.watch b l) ∈ xs := by
  have launch := (r.local_value hd path (Nat.zero_le 3) (Nat.zero_le _)).2
  have first := r.block hd src path (Nat.zero_le 3)
  have second := r.block hd src path (by decide : 1 ≤ 3)
  have third := r.block hd src path (by decide : 2 ≤ 3)
  have last := r.block hd src path (Nat.le_refl 3)
  exact (short r.scale.1 first second third last launch (r.initial hd src.high path)
    (r.join hd z (by decide : 0 < 3)) (r.join hd z (by decide : 1 < 3))
    (r.join hd z (by decide : 2 < 3))).1

def follow (b h g d s : Nat) (y : Int) : Nat → Int
  | 0 => y
  | t+1 => step b h (coeff b g d) (s+t) (follow b h g d s y t)

theorem Trace.continue (path : Trace b h g d M allow z)
    (beginAt : b^(h-1)-h*h ≤ s) (endAt : s+t ≤ b^(h-1)) :
    follow b h g d s (z s) t = z (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [follow,ih (by omega),← path.move (s+t) (by omega) (by omega)]
    rfl

def replay (b l h g d y : Nat) : Int :=
  let s := clock b l h d 3 + PreFourth.watch b l
  follow b h g d s (↑y-↑(PreShort.pivot b l)) (b^(h-1)-s)

theorem Ready.replay_eq (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (path : Trace b h g d M allow z) :
    replay b l h g d (word b l h d 3 z (PreFourth.watch b l)) = z (b^(h-1)) := by
  let s := clock b l h d 3 + PreFourth.watch b l
  obtain ⟨left,right⟩ := r.inside hd (Nat.le_refl _) r.observation
  have state := (r.local_value hd path (Nat.le_refl _) r.observation).1
  have value : (↑(word b l h d 3 z (PreFourth.watch b l)) : Int) -
      ↑(PreShort.pivot b l) = z s := by unfold s; omega
  have t : s ≤ b^(h-1) := Nat.le_of_lt right
  have endpt := Nat.add_sub_of_le t
  unfold replay
  dsimp only
  rw [value,path.continue left (Nat.le_of_eq endpt),endpt]

def casesAt (b l h g : Nat) (xs : List Nat) (n : Nat) :=
  (List.range n).flatMap (fun d => xs.map (replay b l h g d))

theorem count (b l h g : Nat) (xs : List Nat) (n : Nat) :
    (casesAt b l h g xs n).length = n*xs.length := by
  unfold casesAt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp

/-- LastReset §2 with a uniform bound over all the short price offsets.
The prefix does not need any observations before the last h² inputs. -/
theorem law (src : PreShort.Input b g K a allow) (M : Nat) :
    ∃ B N, ∀ l ≥ N, ∀ h L, Scale b l h L →
      ∃ ys : List Int, ys.length ≤ B ∧
        ∀ d, d+4 ≤ 3*b/5 → ∀ z, Trace b h g d M allow z → z (b^(h-1)) ∈ ys := by
  obtain ⟨B,N,data⟩ := PreFourth.short src
  obtain ⟨J,fit⟩ := ready src.base M
  refine ⟨b*B,N+J,?_⟩
  intro l hl h L scale
  have r := fit l (by omega) h L scale
  obtain ⟨xs,small,short⟩ := data l (by omega)
  refine ⟨casesAt b l h g xs b,by rw [count]; exact Nat.mul_le_mul_left _ small,?_⟩
  intro d hd z path
  have hb := src.base
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨_,r.capture hd src path short,r.replay_eq hd path⟩⟩

end Classification.General.PreResetInner

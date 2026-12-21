import Classification.Decimal.PairCycle.Track

namespace Classification.Decimal.PairCycle
open Envelope (Track excessPhase originPhase removeClock)

variable {p c d i j x y c' d' B H V W n Q J L R : Nat}

/-- A nonempty decimal suffix makes the removed clock prefix even,
    preserving the position in the alternating pair. -/
theorem Stamp.removeClock (tag : Stamp p c d (Q*10^n+i) x) (hn : 1≤n) :
    Stamp p c (d+D.s Q) i x := by
  have even : 2 ∣ Q*10^n :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.pow_dvd_pow 10 hn)) Q
  unfold Stamp at tag
  rw [originPhase,show (Q*10^n+i)%2=i%2 by omega] at tag
  exact tag

theorem Stamp.excess (tag : Stamp p c d i x) (balance : c'+d=c+D.s B+d')
    (top : B≤x) : Stamp p c' d' i (x-B) := by
  unfold Stamp at tag
  rw [excessPhase balance top] at tag
  exact tag

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d=c+D.s B+d')
    (inject : ∀ z<B, z+D.s z+c≤B+H+d)
    (small : x≤B+H) (tag : Stamp p c d i x)
    (path : Track c d i x j y) (top : B≤y) :
    ∃ k v, v≤H ∧ Stamp p c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction path with
  | start =>
    exact ⟨i,x-B,by omega,tag.excess balance top,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v<B
    · have b := inject v before
      have g := tag.last (Track.step past step e)
      exact ⟨t+1,w-B,by omega,g.excess balance top,.start⟩
    have low : B≤v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (hn : 1≤n) (balance : c'+(d+D.s Q)=c+D.s B+d')
    (inject : ∀ z<B, z+D.s z+c≤B+H+(d+D.s Q))
    (g : Bound p c' d' (10^n) H V W) :
    Block p c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag path
  by_cases top : B≤y
  · have lo := path.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact path
    have tagged : Stamp p c (d+D.s Q) (i-Q*10^n) x := by
      apply Stamp.removeClock (Q:=Q) (n:=n) _ hn
      rw [Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (R=0) or advance at a fixed speed. -/
theorem concat (step : W≤R+H)
    (blocks : ∀ t≤n, Block p c d (J+t*L) L (B+t*R) H V W) :
    Block p c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag path
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L≤i
    · have u := right late hj (by omega) tag path
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j<J+(n+1)*L
    · have b := left hi (by omega) hx tag path
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := path.cutAt (by omega : i≤J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (tag.last l) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

/-- A peak and return estimate on a word works at every longer
    power of ten, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (pos : 1≤n) (hm : n≤m)
    (localRule : ∀ b, Bound p c (d+b) (10^n) H V H) :
    Bound p c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤t) :
      Block p c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+D.s q) pos _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.PairCycle

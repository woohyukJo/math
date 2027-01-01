import Classification.General.PreFourthThree

/-!
The original two short-word tests still apply to prices g+2 and
g+1. The strong comparison has the same clock and state cuts as
before and a lower translated price.
-/
namespace Classification.General.PreFourth

open PreShort PreDelay

variable {b l k g K L : Nat} {d : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem strong2 (src : Input b g K d allow) :
    Step b ((g : Int)+2-↑(b-low07 b : Nat)) allow (clock54 b*b)
      ((b-low07 b+1)*b^2) (b^2) (b^3-1) := by
  have hb := src.base
  have cost := src.high
  obtain ⟨_,_,valid,seg⟩ := costs hb src.top
  let A := (g : Int)+2-↑(b-low07 b : Nat)
  have high : A+↑(bump b) ≤ ↑g := by unfold A bump H low07; omega
  have price := line_price hb src.span (by omega) src.peak src.speed valid high true
  rw [Int.add_sub_cancel] at price
  exact single (c := strongCut b) hb src.rot price seg

theorem after2 (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, Exclude b l g 2 allow (low07 b) 1 (clock54 b) b := by
  have hb := src.base
  obtain ⟨M,out⟩ := strong2 src
  refine ⟨M+2,?_⟩
  intro l hl
  obtain ⟨k,e⟩ := Nat.le.dest (by omega : 2 ≤ l)
  rw [Nat.add_comm] at e
  subst l
  intro lo hi x p lt start _ stop init top ok phase
  apply Nat.lt_of_not_ge
  intro hit
  have hm : 1 ≤ low07 b ∧ low07 b ≤ b := by unfold low07; omega
  obtain ⟨move,tag⟩ := lift (by omega : 2 ≤ b) hm.1 hm.2 lt stop top phase hit
  let Y := (b-low07 b)*b^(k+2)
  let y := fun t => Y+x t
  have hit' : PortionHit b ((g : Int)+2-↑(b-low07 b : Nat)) (b^(3+k)) lo hi y
      (b^(k+2+1)-hi) (y hi-b^(k+2+1)) := by
    rw [show 3+k=k+2+1 by omega]
    exact move
  have time : clock54 b*b*b^k ≤ lo := by
    rw [Nat.mul_assoc,← Nat.pow_succ']
    exact start
  have height : record b k lo hi y (clock54 b*b) ≤ (b-low07 b+1)*b^2*b^k := by
    rw [record,hit'.record_start time,Nat.mul_assoc (b-low07 b+1),← Nat.pow_add,
      Nat.add_comm 2,Nat.succ_mul]
    unfold y Y
    rw [Nat.one_mul] at init
    omega
  have bound := out k (by omega) hit' ok tag height
  have limit : hi ≤ b^2*b^k := by rw [← Nat.pow_add,Nat.add_comm 2]; exact stop
  rw [record,hit'.record_end limit,Nat.sub_mul,Nat.one_mul,← Nat.pow_add] at bound
  have := Nat.pow_pos (by omega : 0 < b) (n := 3+k)
  have := Nat.pow_pos (by omega : 0 < b) (n := k)
  omega

structure FinalPair (b l g : Nat) (allow : Int → Prop) : Prop where
  first2 : Exclude b l g 2 allow (b-9) (row30 b) 0 (clock54 b)
  reset2 : Exclude b l g 2 allow (b-9) (row07 b) 0 (clock78 b)
  end2 : Exclude b l g 2 allow (low07 b) 1 (clock54 b) b
  first1 : Exclude b l g 1 allow (b-9) (row07 b) 0 (clock78 b)

theorem last_pair (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, FinalPair b l g allow := by
  have hb := src.base
  obtain ⟨left,right,_⟩ := costs hb src.top
  have early : 0 < clock54 b := by unfold clock54; omega
  have late : 0 < clock78 b := by unfold clock78; omega
  obtain ⟨A,a⟩ := src.exclude (by decide : 2 ≤ 9) early left
  obtain ⟨B,b'⟩ := src.exclude (by decide : 2 ≤ 9) late right
  obtain ⟨C,c⟩ := after2 src
  obtain ⟨D,d'⟩ := src.exclude (by decide : 1 ≤ 9) late right
  exact ⟨A+B+C+D,fun l hl => ⟨a l (by omega),b' l (by omega),c l (by omega),d' l (by omega)⟩⟩

theorem FinalPair.two (tail : FinalPair b l g allow) (src : Input b g K d allow)
    (room : Room b l K) (window : Window b l L)
    (word : Word b l g 2 L allow x) (force : Force b l g 2 allow)
    (init : x 0 ≤ pivot b l+bill b l) (ready : Entry6 b l (x 0))
    (low : b^l ≤ 1000*x 0) : x (b^l) < low07 b*b^l := by
  have hb := room.base
  have cap := room.budget
  have large := room.space
  have pos : b^l ≤ low07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold low07; omega)
  by_cases hit : pivot b l ≤ x 0
  · have reset := word.reset room window src.high (by decide) init (by omega) hit
    rw [Nat.zero_add] at reset
    have small := window.1
    have after : b^l ≤ 1000*x 1 := by omega
    obtain ⟨t,ht,ht',reached⟩ := word.hit force (Nat.le_refl 1) after
    have lim : b^l ≤ row07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold row07; omega)
    have late : clock78 b*b^(l-1) < t := by
      apply Nat.lt_of_not_ge
      intro e
      have := Exclude.until tail.reset2 word (Nat.le_refl _) (by change x 1 < pivot b l; omega)
        (by omega) (by rw [Nat.zero_mul]; omega) ht (by omega) e
      exact Nat.not_le_of_gt this reached
    have fresh := word.reset room window src.high (by decide) init ht' reached
    have := src.late room word window (by decide) (by omega : clock78 b*b^(l-1) ≤ t+1)
      ht' fresh.2.1
    omega
  have h₀ := Or.resolve_right ready hit
  obtain ⟨t,ht,ht',reached⟩ := word.hit force (Nat.zero_le _) low
  have late : clock54 b*b^(l-1) < t := by
    apply Nat.lt_of_not_ge
    intro e
    have := Exclude.until tail.first2 word (Nat.le_refl _) (Nat.lt_of_not_ge hit) h₀
      (by rw [Nat.zero_mul]; omega) ht (by omega) e
    exact Nat.not_le_of_gt this reached
  have fresh := word.reset room window src.high (by decide) init ht' reached
  exact Exclude.until tail.end2 word (by unfold low07; omega) (by omega : x (t+1) < low07 b*b^l)
    (by rw [Nat.one_mul]; omega) (by omega) ht' (Nat.le_refl _) (Nat.le_of_eq room.units.symm)

theorem FinalPair.one (tail : FinalPair b l g allow) (src : Input b g K d allow)
    (room : Room b l K) (window : Window b l L)
    (word : Word b l g 1 L allow x) (hit : ∃ t < b^l, pivot b l ≤ x t)
    (init : x 0 ≤ pivot b l+bill b l) (ready : x 0 < low07 b*b^l)
    : 100*x (b^l) ≤ 3*b^l := by
  have hb := room.base
  have fit : low07 b*b^l ≤ pivot b l :=
    Nat.mul_le_mul_right _ (by unfold low07; omega : low07 b ≤ b-9)
  have cap : low07 b*b^l ≤ row07 b*b^l := Nat.mul_le_mul_right _ (by unfold low07 row07; omega)
  obtain ⟨t,ht',reached⟩ := hit
  have ht := Nat.zero_le t
  have late : clock78 b*b^(l-1) < t := by
    apply Nat.lt_of_not_ge
    intro e
    have := Exclude.until tail.first1 word (Nat.le_refl _) (Nat.lt_of_lt_of_le ready fit) (by omega)
      (by rw [Nat.zero_mul]; omega) ht (by omega) e
    exact Nat.not_le_of_gt this reached
  have fresh := word.reset room window src.high (by decide) init ht' reached
  exact src.late room word window (by decide) (by omega : clock78 b*b^(l-1) ≤ t+1)
    ht' fresh.2.1

/-- For q = 1 the comparison starts at clock zero. Adding H to
the state gives the comparison at g until a hit of (b−8)H. -/
theorem first_one (src : Input b g K d allow) :
    ∃ N, ∀ k ≥ N, ∀ {L : Nat} {x : Nat → Nat},
      Word b (k+1) g 1 L allow x → ∃ t < b^(k+1), pivot b (k+1) ≤ x t := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  obtain ⟨N,M,pass⟩ := src.pass
  refine ⟨N+M,?_⟩
  intro k hk L x word
  apply Classical.byContradiction
  intro missed
  have prior (t : Nat) (ht : t < b^(k+1)) : x t < pivot b (k+1) :=
    Nat.lt_of_not_ge fun h => missed ⟨t,ht,h⟩
  have seg := word.ordinary (s := 0) (Nat.le_refl _) (fun t _ ht => prior t ht)
  obtain ⟨p,ok,phase⟩ := word.phase
  let H := b^(k+1)
  let Y := 1*H
  have height : Y+pivot b (k+1) = (b-8)*H := by
    unfold Y H pivot
    rw [← Nat.add_mul,show 1+(b-9)=b-8 by omega]
  have upper : (b-8)*H < b^(k+1+1) := by
    rw [Nat.pow_succ' (n := k+1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega : b-8 < b) (Nat.pow_pos (by omega))
  have bound (t : Nat) (ht : t < H) : Y+x t < (b-8)*H := by
    rw [← height]
    exact Nat.add_lt_add_left (prior t ht) _
  obtain ⟨move,tag⟩ := WidePrice.add_head hb' seg phase
    (fun t _ ht => Nat.lt_trans (bound t ht) upper) 1 (show Y=1*b^(k+1) from rfl) (by omega)
  rw [Int.add_sub_cancel] at move tag
  let y := fun t => (↑(Y+x t) : Int)
  have limit : (b-8+1)*b^k < H := by
    unfold H
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega : b-8+1 < b) (Nat.pow_pos (by omega))
  have start : (M : Int) ≤ y 0 := by
    have : k+1 < H := pow_grows hb' _
    unfold y Y
    rw [Nat.one_mul]
    omega
  have step (t : Nat) (ht : t < (b-8+1)*b^k) (_ : 0 ≤ y t) :
      y (t+1) = Chart.positive b g t (y t).toNat := by
    unfold y
    rw [Int.toNat_ofNat]
    exact move t (Nat.zero_le _) (Nat.lt_trans ht limit)
  obtain ⟨t,ht,hit⟩ := pass k (by omega) (b-8) (by omega) (by omega) p y ok
    (tag 0 (Nat.le_refl _) (Nat.zero_le _)) start step
  have := bound t (by omega)
  change ↑((b-8)*H) ≤ (↑(Y+x t) : Int) at hit
  omega

end Classification.General.PreFourth

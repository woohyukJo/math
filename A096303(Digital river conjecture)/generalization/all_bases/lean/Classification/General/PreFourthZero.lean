import Classification.General.PreFourthPass

/-! Uniformly many fourth outputs at the original comparison price.
The possible record set stabilizes. The exact state at the observation
clock is a function of the mark, even when it describes a miss. -/
namespace Classification.General.PreFourth

open PreShort PreTerminal

variable {b k g K l N U : Nat} {d : Int} {allow : Int → Prop}

def watch (b l : Nat) := 2*b^(l-1)+1

theorem watch_eq (hb : 2 ≤ b) (hl : 1 ≤ l) :
    watch b l = 2*(b^l/b)+1 := by
  have eq : b*b^(l-1) = b^l := by rw [← Nat.pow_succ',show (l-1).succ=l by omega]
  unfold watch
  rw [← eq,Nat.mul_div_cancel_left _ (by omega)]

def OrdinaryZero (b l g : Nat) (allow : Int → Prop) : Prop :=
  ∀ {L : Nat} {x : Nat → Nat}, Word b l g 0 L allow x →
    100*x 0 ≤ 3*b^l →
    (∀ t ≤ watch b l, x t < pivot b l) ∧
    ExactPortion b (g : Nat) 0 (watch b l) x ∧
    ∃ p, allow p ∧ PortionPhase b (g : Nat) 0 (watch b l) x p

theorem ordinary_zero (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, OrdinaryZero b l g allow := by
  have hb := src.base
  obtain ⟨N,exclude⟩ := src.exclude (by decide : 0 ≤ 9)
    (by unfold clock78; omega : 0 < clock78 b) (costs hb src.top).2.1
  obtain ⟨M,wide⟩ := rooms hb K
  refine ⟨M+N,?_⟩
  intro l hl L x word small
  have room := wide l (by omega)
  have cap := room.budget
  have fit := room.space
  have lim : b^l ≤ row07 b*b^l := Nat.le_mul_of_pos_left _ (by unfold row07; omega)
  have big := Nat.mul_le_mul_right (b^(l-1)) hb
  rw [room.units] at big
  have pos := Nat.pow_pos (by omega : 0 < b) (n := l-1)
  have upper := Nat.mul_le_mul_right (b^(l-1)) (by unfold clock78; omega : 3 ≤ clock78 b)
  have last : watch b l ≤ b^l := by unfold watch; omega
  have before (t : Nat) (ht : t ≤ watch b l) : x t < pivot b l :=
    Exclude.until (exclude l (by omega)) word (Nat.le_refl _)
      (by change x 0 < pivot b l; omega) (by omega) (by rw [Nat.zero_mul]; omega)
      (Nat.zero_le _) (by omega) (by unfold watch at ht; omega)
  obtain ⟨p,ok,phase⟩ := word.phase
  have price : (↑g : Int)+↑(0 : Nat) = ↑(g : Nat) := by omega
  have seg := word.ordinary (s := 0) last (fun j _ hj => before j (Nat.le_of_lt hj))
  rw [price] at seg phase
  exact ⟨before,seg,p,ok,phase.restrict (Nat.le_refl _) last⟩

def ZeroImage (b l g : Nat) (allow : Int → Prop) (xs : List Nat) : Prop :=
  ∀ {L : Nat} {x : Nat → Nat}, Word b l g 0 L allow x →
    b^l ≤ 1000*x 0 → 100*x 0 ≤ 3*b^l →
    x (watch b l) ∈ xs ∧ ∀ t ≤ watch b l, x t < pivot b l

private def Replayed (b g k : Nat) (c : Mark) (v : Nat) : Prop :=
  ∃ (t : Nat) (x : Nat → Nat), Event (2*b^k) (2*b^(k+1)) 0 t x c ∧
    ExactPortion b g 0 (2*b^k+1) x ∧ x (2*b^k+1) = v

private theorem unique {c : Mark} {v w : Nat}
    (a : Replayed b g k c v) (e : Replayed b g k c w) : v = w := by
  obtain ⟨s,x,ex,px,rfl⟩ := a
  obtain ⟨t,y,ey,py,rfl⟩ := e
  have hx := ex.clock
  have hy := ey.clock
  have st : s = t := by omega
  subst s
  have vx := ex.value
  have vy := ey.value
  exact agree (px.restrict (Nat.zero_le t) (Nat.le_refl _))
    (py.restrict (Nat.zero_le t) (Nat.le_refl _)) (by omega) (by omega) (Nat.le_refl _)

private theorem library (all : ∀ k ≥ N, Stage b g d allow K U k) :
    ∃ J, ∃ xs : List Mark, ∀ k ≥ J, ∀ c, Record b g allow K U k c → c ∈ xs := by
  obtain ⟨H,large,P,fixed⟩ := PreTag.freeze all
  obtain ⟨xs,cover⟩ := (all H large).finite
  refine ⟨H,xs,?_⟩
  intro k hk c seen
  exact cover c ((fixed.same H (Nat.le_refl _) c).mp ((fixed.same k hk c).mpr seen))

theorem zero_list (src : Input b g K d allow) :
    ∃ B N, ∀ l ≥ N, ∃ xs : List Nat, xs.length ≤ B ∧ ZeroImage b l g allow xs := by
  classical
  have hb := src.base
  have hg := src.high
  have low := src.low
  have cap : (g : Int) ≤ ↑b := by omega
  have delay : Delay b g allow :=
    PreDelay.bound hb src.top src.span cap src.rot src.peak src.speed
  obtain ⟨U,N,all⟩ := stages hb (by have := src.span;omega) src.below (by omega) cap src.rot src.peak src.speed delay
  obtain ⟨J,marks,cover⟩ := library all
  obtain ⟨M,pass⟩ := long src
  obtain ⟨P,plain⟩ := ordinary_zero src
  refine ⟨marks.length,N+J+M+P+1,?_⟩
  rintro (_|k) hk
  · omega
  let replay (c : Mark) := if e : ∃ v, Replayed b g k c v then Classical.choose e else 0
  refine ⟨marks.map replay,by rw [List.length_map]; omega,?_⟩
  intro L x word start small
  obtain ⟨before,path,p,ok,phase⟩ := plain (k+1) (by omega) word small
  obtain ⟨t,c,rec',ev⟩ := second (all k (by omega)) (pass k (by omega)) ok start small path phase
  have verified : Replayed b g k c (x (watch b (k+1))) := ⟨t,x,ev,path,rfl⟩
  have found : ∃ v, Replayed b g k c v := ⟨_,verified⟩
  have eq : replay c = x (watch b (k+1)) := by
    rw [show replay c = Classical.choose found by unfold replay; rw [dif_pos found]]
    exact unique (Classical.choose_spec found) verified
  exact ⟨List.mem_map.mpr ⟨c,cover k (by omega) c rec',eq⟩,before⟩

end Classification.General.PreFourth

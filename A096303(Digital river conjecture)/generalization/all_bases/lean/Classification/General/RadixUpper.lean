import Classification.General.RadixClock
import Classification.General.PreHigh

/-! The largest low representative gives a uniform passage bound for every group, independently of all small-base tables. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

structure Top (c : Orbit b) (L : Nat) : Prop where
  low : Low c L
  max : ∀ {x}, Low c x → x≤L

theorem Orbit.top (c : Orbit b) : ∃ L, Top c L := by
  have goal (n : Nat) (cap : ∀ x, Low c x → x≤n) : ∃ L, Top c L := by
    induction n with
    | zero =>
      have := cap _ c.low
      have := c.pos;omega
    | succ n ih =>
      by_cases hi : Low c (n+1)
      · exact ⟨n+1,hi,fun {x} hx => cap x hx⟩
      apply ih
      intro x l
      have := cap _ l
      have ne : x≠n+1 := by intro e;exact hi (e ▸ l)
      omega
  exact goal b (fun x l => by have := l.2;omega)

theorem Top.quarter (a : Top c L) : b-1≤4*L := by
  obtain ⟨⟨i,hit⟩,low⟩ := a.low
  have pos := a.low.pos
  have h := c.step i
  rw [hit] at h
  apply Nat.le_of_not_gt;intro bad
  have := a.max (x:=2*L) ⟨⟨i+1,by omega⟩,by omega⟩
  omega

theorem Top.fast (a : Top c L) (hb : 128≤b) (lo : L+3≤f) (i : Nat) :
    Physical.Pre.Fast b f (c.Group i) := by
  have top : PreHigh.Ceiling c.asRow L :=
    ⟨a.quarter,fun j h => a.max (x:=c.atIndex j) ⟨⟨j,rfl⟩,h⟩⟩
  rw [← c.rowGroup]
  exact PreHigh.fast_of_ceiling top hb lo i

theorem Top.bound (a : Top c L) (hb : 128≤b) (miss : ¬Physical.Pre.Fast b f (c.Group i)) :
    f≤L+2 := Nat.le_of_not_gt (fun gt => miss (a.fast hb gt i))

end Classification.General.Radix

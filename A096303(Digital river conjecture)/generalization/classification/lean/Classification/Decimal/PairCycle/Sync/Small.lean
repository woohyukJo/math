import Classification.Decimal.PairCycle.Sync.Lag
import Classification.Decimal.PairCycle.Sync.Hit
import Classification.Decimal.PairCycle.Sync.Launch
import Classification.Decimal.PairCycle.Sync.Replay

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {k T K e B i x z : Nat} {y : Nat → Int}

theorem sizeWidth (hk : 1111≤k) : 40*k≤width k ∧ 1000000≤width k := by
  let p := k/40
  have big : 300*(p-1)+600<10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have d : 10^p=10^(p-1)*10 := by rw [← Nat.pow_succ,show (p-1).succ=p by unfold p;omega]
  have large : 1000000≤10^p := D.pow_mono (by unfold p;omega : 6≤p)
  change 40*k≤10^p ∧ 1000000≤10^p
  have : k≤40*p+39 := by unfold p;omega
  omega

/-- A late segment that ends on an aligned boundary returns to its floor.
    Here the boundary has leading digit nine. -/
theorem lateEnd (hk : 1111≤k) (low : x≤40*k) (lo : start k≤i)
    (tag : Stamp 6 0 0 i x) (path : Track 0 0 i x (9*10^k) z) : z≤width k := by
  let b := 2*(k/40)+10
  let n := 9*10^(k-b)-2
  have size : 3≤k/40 ∧ 1≤b ∧ b≤k := by unfold b;omega
  have pos : 0<10^(k-b) := D.pow_pos _
  have eq : start k+(n+1)*10^b=9*10^k := by
    change 10^b+_=_
    rw [Nat.add_comm,← Nat.succ_mul,show (n+1).succ=9*10^(k-b) by unfold n;omega,
      Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel size.2.2]
  have blocks (t : Nat) (_ht : t≤n) :
      Block 6 0 0 (start k+t*10^b) (10^b) (0+t*0) (width k) (cap k) (width k) := by
    change Block 6 0 0 (10^b+t*10^b) _ _ _ _ _
    rw [Nat.add_comm (10^b),← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    apply translate (n:=b) (c':=0) (d':=D.s (t+1)) size.2.1 _ _
      (longFloor size.1 (Nat.le_refl b) (.inr ⟨rfl,D.s_pos _ (by omega)⟩))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have := sizeWidth hk
  simpa only [Nat.zero_add] using (g lo (Nat.le_of_eq eq.symm) (by omega) tag path).2 eq.symm

theorem firstWord (g : Word k T K e B y) (typeB : T=9*10^k) :
    20*dist T (y (B-T))+10^k≤20*T := by
  have hk := g.data.big
  have big := g.data.grow
  have pow : 10^k=10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]
  by_cases top : (T:Int)≤y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i=T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag
  have lt : dist (9*10^k) (y (B-i))≤9*10^k-10^(k-1) := by rw [← typeB];omega
  have b := endLag (by omega : 96≤k) lt lag
  rw [← typeB] at b
  omega

theorem secondWord (g : Word k T K e B y) (typeB : T=9*10^k ∧ B=10*10^k)
    (nonneg : 0≤y B) (gap : 20*dist T (y B)+10^k≤20*T) :
    dist T (y (B-T))≤width k := by
  obtain ⟨i,t,a,b,c⟩ := launch g typeB nonneg gap
  obtain ⟨j,time,lim,neg⟩ := hit g t a b c
  by_cases top : (T:Int)≤y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨l,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have late : j<l := by
    by_cases early : l≤j
    · have := (q j early lim).1;omega
    omega
  have small := g.smallStart q le sm
  have path := Envelope.fromPath (g.part q le (Nat.le_refl _))
  have tag := ofTag (.inr rfl) (g.tag le (q _ (Nat.le_refl _) le))
  rw [typeB.1] at path tag small ⊢
  exact lateEnd g.data.big (by omega : dist (9*10^k) (y (B-l))≤40*k) (by omega) tag path

theorem shortWord (g : Word k T K e B y) (typeB : T=10^k) :
    dist T (y (B-T))≤width k := by
  have hk := g.data.big
  have size := sizeWidth hk
  have kEq : k=1111 := by have := g.data.kind;have := g.data.grow;omega
  by_cases top : (T:Int)≤y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i=T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag small
  have actual : dist (10^k) (y (B-i))≤40000 := by omega
  have b := fixedGap (by omega : 6≤k) actual lag
  rw [← typeB] at b
  omega

theorem smallFinish : SmallFinish := by
  intro k T K e y r
  rcases r.data.kind with a|a
  · have g : Word k T K e (2*10^k) y := ⟨r,.inl ⟨a.2.1,rfl⟩⟩
    have b := shortWord g a.2.1
    rwa [show 2*10^k-T=10^k by have := a.2.1;omega] at b
  have eq := a.2.1
  have first : Word k T K e (19*10^k) y := ⟨r,.inr ⟨eq,.inl rfl⟩⟩
  have second : Word k T K e (10*10^k) y := ⟨r,.inr ⟨eq,.inr rfl⟩⟩
  have b := firstWord first eq
  have nonneg := first.nonnegative
  rw [show 19*10^k-T=10*10^k by omega] at b nonneg
  have h := secondWord second ⟨eq,rfl⟩ nonneg b
  rwa [show 10*10^k-T=10^k by omega] at h

end Classification.Decimal.PairCycle.Sync

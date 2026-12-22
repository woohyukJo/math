import Classification.Decimal.PairCycle.Sync.Data

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish U W Phase tickPhase)

variable {k T K e : Nat}

private theorem widthRoom (hk : 1111≤k) : 40*k≤width k := by
  let p := k/40
  have g : 300*(p-1)+600<10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have eq : width k=10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ=p by unfold p;omega]
    rfl
  have : k<40*(p+1) := by unfold p;omega
  omega

/-- The short initial scale and the later tower scales use different
    prefixes. Only the latter require the sharper bound on the excess. -/
private theorem window (g : Data k T K e) :
    ∃ V, D.Rev 1 (K+1) (T+V) false ∧ V≤width k ∧ (T=9*10^k → 2*V≤19*k) := by
  have side := g.range
  have grow := g.grow
  rcases g.kind with ⟨small,eq,_,_⟩ | ⟨shape,eq,_,_⟩
  · refine ⟨10^11,?_,D.pow_mono (by omega : 11≤k/40),by omega⟩
    rw [eq]
    apply D.powPivot (C:=1) (L:=10100) k
    · change K+1≤10^k+10100;omega
    · change ((9*k:Nat):Int)+1≤(10100:Nat);omega
    exact secondRev
  obtain ⟨V,b,lim⟩ := reverseTower shape
  have := widthRoom g.big
  refine ⟨V,?_,by omega,fun _ => lim⟩
  rw [eq]
  apply D.pivotRev (P:=9*10^k) (C:=1) (L:=9*k+8) (by omega)
  · intro x hx
    have hi : x/10^k<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos k)).mpr hx
    have digits : D.s x=D.s (x/10^k)+D.s (x%10^k) := D.splitDigit x k
    rw [D.small (x/10^k) (by change x/10^k<10;omega)] at digits
    have : D.s (x%10^k)≤9*k := D.lowDigits k _ (Nat.mod_lt _ (D.pow_pos k))
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact b

/-- Thread any invariant down the ticks and retain the actual state
    at each time, with equality of the final outputs. -/
private theorem history (K e : Nat) (ok : Nat → Int → Prop) (N : Nat)
    (next : ∀ n<N, ∀ x, ok (n+1) x → ok n (tick K e (n+1) x))
    {n : Nat} {x : Int} (lim : n≤N) (init : ok n x) :
    ∃ y : Nat → Int, y n=x ∧ (∀ t<n, y t=tick K e (t+1) (y (t+1))) ∧
      ∀ t≤n, ok t (y t) ∧ finish K e n x=finish K e t (y t) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,by intro;omega,?_⟩
    intro t ht
    rw [show t=0 by omega]
    exact ⟨init,rfl⟩
  | succ n ih =>
    obtain ⟨y,eq,step,safe⟩ := ih (by omega) (next n lim x init)
    let z := fun t => if t≤n then y t else x
    have top : z (n+1)=x := if_neg (by omega)
    have keep (t : Nat) (ht : t≤n) : z t=y t := if_pos ht
    refine ⟨z,top,?_,?_⟩
    · intro t ht
      rw [keep t (by omega)]
      by_cases last : t=n
      · rw [last,top,eq]
      rw [keep (t+1) (by omega)]
      exact step t (by omega)
    intro t ht
    by_cases last : t=n+1
    · rw [last,top]
      exact ⟨init,rfl⟩
    rw [keep t (by omega),finish]
    exact safe t (by omega)

private theorem lastLow (g : Data k T K e) {t : Nat} (lim : t≤19*10^k)
    {v : Int} (low : -(K:Int)≤2*v) : -((9*k+18:Nat):Int)≤tick K e (t+1) v := by
  have := g.range
  have := g.grow
  have digits (i : Nat) (hi : i≤19*10^k+1) : D.s i≤9*(k+2) :=
    D.lowDigits (k+2) i (by change i<10^(k+2);rw [Nat.pow_add];omega)
  rw [tick,Nat.add_sub_cancel]
  split
  · have := digits t (by omega)
    omega
  have := digits (t+e) (by omega)
  have := digits (-1-v).toNat (by omega)
  omega

theorem ribbon {k T K e : Nat} (g : Data k T K e) {x : Int}
    (lo : -(W K:Int)≤x) (hi : x≤(W K:Int)) (ph : Phase (U K) x) :
    ∃ y, Ribbon k T K e y ∧ finish K e (U K) x=finish K e (19*10^k) (y (19*10^k)) := by
  have := g.big
  have := g.range
  have := g.grow
  have big : 9998≤K := by omega
  have time : 19*10^k<U K-size K := by
    have a : 10^(k+2)≤size K := D.pow_mono (by omega : k+2≤K/36)
    have b : 2*size K<U K := D.double (by omega : K/36<K/18)
    rw [Nat.pow_add] at a
    omega
  obtain ⟨z,l,u,p,output⟩ := bulk big (by omega : e≤1) g.balance lo hi ph
  obtain ⟨V,rev,wide,tight⟩ := window g
  obtain ⟨f,b⟩ := rev 1 (by decide)
  let ok := fun t v => -(K:Int)≤2*v ∧ v≤(f t:Int) ∧ Phase t v
  have next (n : Nat) (lim : n<U K) (v : Int) (old : ok (n+1) v) :
      ok n (tick K e (n+1) v) := by
    obtain ⟨low,top,tag⟩ := old
    have bound (i : Nat) (h : i≤U K) : D.s i≤9*(K/18) :=
      D.lowInclusive (u:=K/18) (by omega) h
    refine ⟨?_,?_,tickPhase g.balance (by omega) tag⟩
    · rw [tick,Nat.add_sub_cancel]
      split
      · have := bound n (by omega)
        omega
      have := bound (n+e) (by omega)
      have := Speed.shortDigits (by omega : 64≤K/18)
        (by omega : (-1-v).toNat≤81*(K/18))
      omega
    rw [tick,Nat.add_sub_cancel]
    split
    · have := (b n).2.2 v.toNat (by omega) (by intro;contradiction)
      unfold ZeroCycle.Short.Radix.F at this
      omega
    have := (b n).1
    omega
  have start : ok (U K-size K) z := ⟨l,by have := (b (U K-size K)).1;omega,p⟩
  obtain ⟨y,_,step,safe⟩ := history K e ok (U K) next (Nat.sub_le _ _) start
  have bound (t : Nat) (ht : t≤19*10^k) : y t≤((T+V:Nat):Int) := by
    have h := (safe t (by omega)).1.2.1
    have := (b t).2.1
    omega
  refine ⟨y,⟨g,fun t ht => step t (by omega),fun t ht => (safe t (by omega)).1.2.2,
    ?_,?_,?_⟩,output.trans (safe _ (by omega)).2⟩
  · intro t ht
    rw [step t (by omega)]
    exact lastLow g ht (safe (t+1) (by omega)).1.1
  · intro t ht
    have := bound t ht
    omega
  intro eq t ht
  have := tight eq
  have := bound t ht
  omega

end Classification.Decimal.PairCycle.Sync

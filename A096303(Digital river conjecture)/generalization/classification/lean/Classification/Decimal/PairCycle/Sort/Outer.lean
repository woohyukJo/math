import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort

def LocalMeeting (h : Nat) := ∃ z, z<10^(h+h+2) ∧
  ∀ x≤9*10^(h+h), ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    D.Reaches (10^h-9*h-2) x z

/-- Choose a prefix of ones whose digit sum changes the given drift
    into the local drift. Its length controls both entry overshoots. -/
theorem outer (g : ∀ L, ∃ h≥L, LocalMeeting h) (e : Nat) :
    OneLabel 10 e 9 decLabel 3 := by
  intro x y hx hy lx ly
  obtain ⟨h,large,z,small,meet⟩ := g (x+y+e+96)
  let d := 10^h-9*h-2
  let k := h+h+2
  let P := D.ones (d-e)
  let N := P*10^k
  have grow : 300*h+600<10^h := Reverse.growth D h (by omega)
  have drift : d+9*h+2=10^h := by unfold d;omega
  obtain ⟨weight,size,lo⟩ := D.onesSpec (d-e)
  have pe : e+D.s P=d := by unfold P;rw [weight];omega
  have lim : x+y≤N := by
    have positive : 0<P := by unfold P;omega
    have := Nat.le_mul_of_pos_left (10^k) positive
    have : k<10^k := D.grows k
    unfold N k at *;omega
  have budget (i : Nat) (hi : i<N) : D.s i+e≤9*10^(h+h)+1 := by
    have len : i<10^(d-e+k) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt size))
    have : D.s i≤9*(d-e+k) := D.lowDigits _ _ len
    have : 10^h≤10^(h+h) := D.pow_mono (by omega : h≤h+h)
    unfold k at *;omega
  have reach (u : Nat) (hu : Permitted e u) (le : u≤x+y) (label : decLabel ((u+e)%9)=3) :
      ∃ j, term 10 e u j=N+z := by
    obtain ⟨v,hv,path⟩ := D.entry hu (Nat.le_trans le lim) budget
    have mark : decLabel ((v+d)%9)=3 := by
      have place : (N+v+e)%9=(v+(e+D.s P))%9 := Gate.labelPrefix D (by decide) e P k v
      obtain ⟨j,eq⟩ := path
      rw [← pe,← place,← eq,← Gate.termIter,table10.invariant (by decide : 2≤D.b)
        (by decide) (by decide : 9 ∣ D.b-1)]
      exact label
    have cases9 : ∀ r : Fin 9, decLabel r.val=3 → r.val=3 ∨ r.val=6 := by decide
    have localPath := meet v hv (cases9 ⟨(v+d)%9,Nat.mod_lt _ (by decide)⟩ mark)
    change D.Reaches d v z at localPath
    rw [← pe] at localPath
    have lifted : D.Reaches e (N+v) (N+z) := D.prefixReach (L:=k) localPath small
    obtain ⟨j,t⟩ := D.reachTrans path lifted
    exact ⟨j,(Gate.termIter D e u j).trans t⟩
  obtain ⟨j,a⟩ := reach x hx (by omega) lx
  obtain ⟨l,b⟩ := reach y hy (by omega) ly
  exact ⟨j,l,a.trans b.symm⟩

end Classification.Decimal.PairCycle.Sort

import Classification.Seven.Rows.Classify

namespace Classification.Seven.Rows

variable {h c b i u : Nat} {v : Nat → Int} {f : Nat → Nat}

theorem late (g : Flow h c v) (lo : (c-1)*7^(h-1)+7^(h-6)≤i)
    (lt : i<7^h) (rep : Repeat h c i (v i)) : (v (7^h)).toNat<7^(h-5) :=
  quiet g lt (by omega) (afterReset g lt rep)

/-- In block two there must be a reset. If there is an early one
    from the left input range, a second one is forced and is late. -/
theorem endTwo (g : Flow h 2 v) (init : v 0=((7^h:Nat):Int)-1-u)
    (start : Domain h 2 u) : (v (7^h)).toNat<7^(h-5) := by
  have hh := g.big
  have len : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have narrow : 7^(h-2)≤7^(h-1) := R.pow_mono (by omega : h-2≤h-1)
  have pos : 0<7^(h-1) := R.pow_pos _
  have a : ∃ i j, i≤j ∧ j<7^h ∧ Repeat h 2 j (v j) ∧
      (v i).toNat≤4*7^(h-3)+7^(h-19) := by
    rcases start with low|⟨near,_⟩
    · obtain ⟨i,time,r⟩ := largeEntry g (.inl rfl) (by simp;omega)
      change i<7^(h-2) at time
      obtain ⟨j,t,l,b⟩ := again g (by omega) r
      exact ⟨i+1,j,t,l,b,smallReset g (by omega) r⟩
    obtain ⟨j,t,b⟩ := fromSmall g
    have : 7^(h-5)≤7^(h-3) := R.pow_mono (by omega : h-5≤h-3)
    have : 0<7^(h-19) := R.pow_pos _
    exact ⟨0,j,Nat.zero_le _,t,b,by omega⟩
  obtain ⟨i,j,lo,lt,r,small⟩ := a
  have b := noEarly (b:=0) g (by decide) (by rw [Nat.zero_mul];omega) lo
  apply late g _ lt r
  have : ¬j≤(0+2)*7^(h-1)+7^(h-6) := fun l => b l small r
  omega

/-- Above the cut, a reset gives a small end. With no such reset,
    start the local comparison at a fresh clock and keep its level. -/
theorem endUpper {d : Nat} (s : Scale h f) (g : Flow h c v)
    (cases : (c=3 ∧ b=1 ∧ d=0) ∨ (c=4 ∧ b=3 ∧ d=1))
    (lo : d*7^(h-1)≤i) (hi : i≤b*7^(h-1))
    (small : (v i).toNat≤4*7^(h-3)+7^(h-19)) :
    (v (7^h)).toNat<7^(h-5) ∨ (((7-b)*7^(h-1):Nat):Int)≤v (7^h)+(7*h:Nat)+1 := by
  have hh := g.big
  by_cases reset : ∃ t, b*7^(h-1)≤t ∧ t<7^h ∧ Repeat h c t (v t)
  · obtain ⟨t,time,lt,r⟩ := reset
    have cost : ¬t≤(d+2)*7^(h-1)+7^(h-6) := fun l =>
      noEarly g (by omega) lo (Nat.le_trans hi time) l small r
    have eq : d+2=c-1 := by omega
    exact .inl (late g (by rw [eq] at cost;omega) lt r)
  have clear (j : Nat) (l : b*7^(h-1)≤j) (u : j<7^h) := fun rep => reset ⟨j,l,u,rep⟩
  obtain ⟨j,start,time,high⟩ := fresh g (by omega) clear
  exact .inr (retain s g (by omega : 1≤7-b ∧ 7-b≤6) (.inl (Nat.sub_add_cancel (by omega)))
    time (by rw [Nat.sub_add_cancel (by omega : 1≤h)];omega) high
      (fun k l => clear k (Nat.le_trans start l)))

end Classification.Seven.Rows

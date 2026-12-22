import Classification.Seven.Early.Moves
import Classification.Seven.Early.Return
import Classification.Seven.Early.Retain

namespace Classification.Seven.Early

variable {n d q l w i x : Nat}

theorem Land.turn (p : Land n i x l d q) (hn : 3≤n)
    (pair : Pair d q) (lo : d/7*7≤l) : Turn n i x d q := by
  obtain ⟨j,y,a,b,h,r⟩ := p
  obtain ⟨t,v,time,s⟩ := regain hn pair (Nat.le_trans (Nat.mul_le_mul_right _ lo) a) b h
  exact ⟨t,v,time,r.trans s⟩

theorem Land.lower (p : Land n i x l d q) (hn : 3≤n)
    (cases : (d=7 ∧ q=11) ∨ (d=14 ∧ q=24) ∨ (d=7 ∧ q=17))
    (lo : w≤q-1) : Turn n i x d w := by
  obtain ⟨j,y,_,b,h,r⟩ := p
  obtain ⟨z,high,s⟩ := retain hn cases b h
  have g := Nat.le_trans (Nat.mul_le_mul_right (7^n) lo) high
  exact ⟨0,z-w*7^n,by decide +kernel,by rw [Nat.add_zero,Nat.add_sub_of_le g];exact r.trans s⟩

theorem walk (hn : 3≤n) (tag : Tagged 3 0 i x) (t : Turn n i x d q)
    (cases : (d=3 ∧ q=7) ∨ (d=11 ∧ q=21) ∨ (d=4 ∧ q=14))
    (co : balanced 3 1 d q=true) (clk : clean d l=true) (space : clean q l=true)
    (pos : 0<l) : Land n i x d (d+l) (q+l) := by
  obtain ⟨j,v,time,p⟩ := t
  obtain ⟨t,w,lim,ready,r⟩ := restart hn cases time (p.tag tag)
  apply move tag (p.trans r) co clk space (Nat.le_refl _)
  intro ph
  have : 49≤7^n := R.pow_mono (by omega : 2≤n)
  have := Nat.le_mul_of_pos_left (7^n) pos
  exact Seven.exit (.inl rfl) ph (div49 _ (by omega)) (by omega) (by omega)

theorem step (hn : 3≤n) (prev : Stage (n+1)) : Stage (n+2) := by
  intro i x t tag
  obtain ⟨j,y,hi,hit,p⟩ := prev t tag
  rw [Nat.pow_succ'] at hit
  have first : Land n i x 0 3 7 := ⟨j,y,by rw [Nat.zero_mul];omega,hi,hit,p⟩
  have a := first.turn hn (by unfold Pair;decide) (by decide +kernel)
  have b : Land n i x 3 7 11 :=
    walk (l:=4) hn tag a (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := b.lower hn (by decide +kernel) (by decide +kernel : 8≤11-1)
  have d : Land n i x 7 8 14 :=
    rush (l:=1) (w:=6) hn tag c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := d.turn hn (by unfold Pair;decide) (by decide +kernel)
  have f : Land n i x 8 11 21 := follow hn tag e (by decide +kernel) (by decide +kernel) (by decide +kernel) prev
  have g := f.turn hn (by unfold Pair;decide) (by decide +kernel)
  have h : Land n i x 11 14 24 :=
    walk (l:=3) hn tag g (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have turn := h.lower hn (by decide +kernel) (by decide +kernel : 21≤24-1)
  have endp : Land n i x 14 21 49 :=
    rush (l:=7) (w:=28) hn tag turn (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u,z,_,lim,top,r⟩ := endp
  rw [show n+2-1=n+1 by omega,Nat.pow_succ',Nat.pow_succ',Nat.pow_succ']
  exact ⟨u,z,by omega,by omega,r⟩

theorem stage {m : Nat} (hm : 4≤m) : Stage m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases small : m=3
    · subst m;intro i x time tag;exact base time tag
    obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1,by omega⟩
    exact step (by omega) (ih (by omega))

end Classification.Seven.Early

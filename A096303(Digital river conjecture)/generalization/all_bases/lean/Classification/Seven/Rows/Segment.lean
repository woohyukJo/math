import Classification.Seven.Rows.Follow
import Classification.Seven.Rows.Quiet

namespace Classification.Seven.Rows
open Clock

private theorem sameEnd {i x j y z : Nat} (p : Path 1 i x j y) (q : Path 1 i x j z) :
    y=z := by
  induction p with
  | refl => exact ((fromPath q).same rfl).symm
  | step eq rest ih =>
    cases q with
    | refl => have := rest.order;omega
    | step other next =>
      rw [Nat.add_right_cancel (eq.trans other.symm)] at ih
      exact ih next

private def Portion (h k : Nat) (v : Nat → Int) :=
  ∃ i x y : Nat, (i=0 ∨ x≤6*h+6) ∧
    v (6*7^(h-2)+k)=((3*7^(h-3)+y:Nat):Int) ∧ Tagged 1 0 i x ∧
    Path 1 i x k y ∧ ∀ j z, i≤j → j≤k → Path 1 i x j z → z<4*7^(h-3)

/-- The last segment above the translated origin is free of resets.
    A reset, a negative state or an entry from below can only produce
    a small excess. -/
theorem segment {h : Nat} {v : Nat → Int} (g : Flow h 4 v)
    (noHigh : ∀ i, 6*7^(h-2)≤i → i≤7^(h-1) → ((7^(h-2):Nat):Int)≤v i →
      ∃ j, i≤j ∧ j<7^(h-1) ∧ Repeat h 4 j (v j))
    (endp : ((3*7^(h-3):Nat):Int)≤v (7^(h-1))) :
    ∃ i x y : Nat, (i=0 ∨ x≤6*h+6) ∧ v (7^(h-1))=((3*7^(h-3)+y:Nat):Int) ∧
      Tagged 1 0 i x ∧ Path 1 i x (7^(h-2)) y ∧
      ∀ j z, i≤j → j≤7^(h-2) → Path 1 i x j z → z<4*7^(h-3) := by
  let A := 6*7^(h-2)
  let B := 3*7^(h-3)
  have hh := g.big
  have size : 300*(h-3)+600<7^(h-3) := Reverse.growth R _ (by omega)
  have big : 10*h<B := by unfold B;omega
  have room : 7^(h-2)=7*7^(h-3) := by rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]
  have eq : A+7^(h-2)=7^(h-1) := by
    unfold A;rw [← Nat.succ_mul,← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have late : 7^(h-1)≤7^h := R.pow_mono (Nat.sub_le _ _)
  have balance : 4+R.s B=1+R.s A := by
    unfold A B
    rw [Early.scaled,Early.scaled,R.small 3 (by decide),R.small 6 (by decide)]
  let Clean (k : Nat) := ∀ t, A+k≤t → t<7^(h-1) → ¬ Repeat h 4 t (v t)
  suffices run : ∀ k, k≤7^(h-2) → Clean k → (B:Int)≤v (A+k) → Portion h k v by
    have r := run (7^(h-2)) (Nat.le_refl _) (by intro;omega)
      (by rw [eq];exact endp)
    unfold Portion at r
    rw [show 6*7^(h-2)+7^(h-2)=7^(h-1) from eq] at r
    exact r
  have below (k : Nat) (hi : k≤7^(h-2)) (clean : Clean k) :
      v (A+k)<((7^(h-2):Nat):Int) := by
    by_cases small : v (A+k)<((7^(h-2):Nat):Int)
    · exact small
    obtain ⟨t,l,u,r⟩ := noHigh (A+k) (by unfold A;omega) (by omega) (by omega)
    exact False.elim (clean t l u r)
  have fresh (k : Nat) (hi : k≤7^(h-2)) (clean : Clean k) (high : (B:Int)≤v (A+k))
      (short : k=0 ∨ v (A+k)≤((B+6*h+6:Nat):Int)) : Portion h k v := by
    let x := (v (A+k)-B).toNat
    have atX : v (A+k)=((B+x:Nat):Int) := by unfold x;omega
    have tag := (g.code (A+k) (by omega)).tag (by omega)
    rw [atX,Int.toNat_ofNat] at tag
    have low := below k hi clean
    refine ⟨k,x,x,by omega,atX,Early.tagLift balance tag,.refl _ _,?_⟩
    intro t z lo last path
    have := (fromPath path).same (by omega)
    unfold B at *;omega
  intro k
  induction k with
  | zero => exact fun hi clean high => fresh _ hi clean high (.inl rfl)
  | succ k ih =>
    intro hi clean high
    by_cases short : v (A+(k+1))≤((B+6*h+6:Nat):Int)
    · exact fresh _ hi clean high (.inr short)
    have time : A+k<7^h := by omega
    have no : ¬ Repeat h 4 (A+k) (v (A+k)) := by
      intro hit
      have b := afterReset g time hit
      rw [Nat.add_assoc A k 1] at b
      omega
    have tick := g.plain time no
    rw [Nat.add_assoc A k 1,trial] at tick
    have prior : (B:Int)≤v (A+k) := by
      split at tick
      · have := g.high (A+k) (by omega)
        have : R.s (v (A+k)).toNat≤6*h := R.lowDigits h _ (by change _<7^h;omega)
        omega
      change v (A+(k+1))=v (A+k)+(6*h:Nat)+4-R.s (-1-v (A+k)).toNat-R.s (A+k+1) at tick
      omega
    have clean' : Clean k := by
      intro t l u
      by_cases same : t=A+k
      · rw [same];exact no
      exact clean t (by omega) u
    obtain ⟨i,x,y,start,atY,tag,path,cap⟩ := ih (by omega) clean' prior
    change v (A+k)=((B+y:Nat):Int) at atY
    let z := (v (A+(k+1))-B).toNat
    have atZ : v (A+(k+1))=((B+z:Nat):Int) := by unfold z;omega
    have step : z+R.s k=y+R.s y+1 := by
      have p := cap k y path.order (Nat.le_refl _) path
      have split : R.s (B+y)=R.s B+R.s y :=
        Early.splitPrefix (h-3) (by decide : Early.clean 3 4=true) p
      have clk : R.s (A+k)=R.s A+R.s k :=
        rightDigits (m:=h-2) (Nat.dvd_mul_left _ _) hi
      rw [if_pos (by omega : 0≤v (A+k)),atY,Int.toNat_ofNat,split,clk] at tick
      omega
    have q : Path 1 i x (k+1) z := path.trans (.step step (.refl _ _))
    refine ⟨i,x,z,start,atZ,tag,q,?_⟩
    intro t u l b r
    by_cases old : t≤k
    · exact cap t u l old r
    rw [show t=k+1 by omega] at r
    rw [sameEnd r q]
    have := below _ hi clean
    unfold B at *;omega

end Classification.Seven.Rows

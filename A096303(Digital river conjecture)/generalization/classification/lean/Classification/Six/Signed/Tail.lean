import Classification.Six.Signed.Frame
import Classification.Six.Signed.Digits
import Classification.Six.Late

namespace Classification.Six.Signed

variable {k d K e V B i : Nat} {y : Nat → Int}

private def distance (k d : Nat) (w : Int) := ((d*6^k:Nat)-1-w:Int).toNat

private def Portion (k d i : Nat) (w : Int) :=
  w<(d*6^k:Nat) → ∃ j x, x≤6^(k/10) ∧ Tagged 1 0 (d-1) j x ∧
    Track 0 (d-1) j x i (distance k d w)

private theorem room (hk : 259≤k) :
    5*k+3≤6^(k/10) ∧ 2*6^(height (k/10))<W (5*k-1) ∧ W (5*k-1)<6^k := by
  have fit := heightFit (k/10)
  have g : 300*(k/10)+600<6^(k/10) := Reverse.growth R _ (by omega)
  exact ⟨by omega,R.double (by omega : height (k/10)<(5*k-1)/25),
    R.powStrict (by omega : (5*k-1)/25<k)⟩

private theorem peak {w : Int} (hk : 259≤k) (time : i≤6^k) (p : Portion k d i w) :
    distance k d w<W (5*k-1) := by
  obtain ⟨_,strict,_⟩ := room hk
  have fit := heightFit (k/10)
  by_cases below : w<(d*6^k:Nat)
  · obtain ⟨j,x,low,tag,path⟩ := p below
    have b := (longFloor (by unfold Kind;decide : Kind 1 0) (by omega : 2≤k/10)
      (by omega : 2*height (k/10)+1≤k) (d-1) time low tag path).1
    exact Nat.lt_of_le_of_lt b strict
  unfold distance;omega

private theorem fresh (hk : 259≤k) (hd : d=1 ∨ d=5) (lim : 6^k≤B)
    (g : Frame K e (d*6^k) V B y) (time : i≤6^k)
    (low : (d*6^k:Nat)≤y (6^k-i)+(6^(k/10):Nat)+1) :
    Portion k d i (y (6^k-i)) := by
  intro below
  refine ⟨i,distance k d (y (6^k-i)),by unfold distance;omega,?_,.start⟩
  apply wordPhase (a:=1) (d:=d) (by omega : 2≤k) _ _ _ (g.stamp (6^k-i) (by omega))
  · omega
  · unfold distance;omega
  omega

/-- Read the negative excess as a forward comparison on the reversed
    clock. Only the initial height may be negative. -/
private theorem portion (hk : 259≤k) (hd : d=1 ∨ d=5) (he : e≤1)
    (par : d*6^k≤K+2) (lim : 6^k≤B) (g : Frame K e (d*6^k) V B y)
    (entry : y (6^k) = -1 ∨ (d*6^k:Nat)≤y (6^k)+(6^(k/10):Nat)+1)
    (time : i≤6^k) :
    (i=0 ∧ y (6^k-i)= -1) ∨ Portion k d i (y (6^k-i)) := by
  obtain ⟨wide,_,size⟩ := room hk
  have floor : 6^k≤d*6^k := Nat.le_mul_of_pos_left _ (by omega)
  induction i with
  | zero =>
    rw [Nat.sub_zero]
    rcases entry with a|b
    · exact .inl ⟨rfl,a⟩
    exact .inr (fresh hk hd lim g (Nat.zero_le _) b)
  | succ i ih =>
    right
    let t := 6^k-(i+1)
    let w := y (6^k-i)
    let z := y t
    have eq : z=step K e 0 (t+1) w := by
      have q := g.tick t (by unfold t;omega)
      rw [show t+1=6^k-i by unfold t;omega] at q
      unfold z w
      rw [show t+1=6^k-i by unfold t;omega]
      exact q
    have cost : R.s t+R.s i=5*k := by
      unfold t
      rw [show 6^k-(i+1)=6^k-1-i by omega]
      exact R.complement _ _ time
    rcases ih (Nat.le_of_lt time) with ⟨_,initial⟩|p
    · change w= -1 at initial
      rw [initial,step,if_neg (by decide),Nat.add_sub_cancel,
        show R.s (-1-(-1:Int)).toNat=0 from R.s_zero] at eq
      have : R.s (t+e)≤5*k := R.lowInclusive (u:=k) (by omega) (by change t+e≤6^k;unfold t;omega)
      apply fresh hk hd lim g time
      change (d*6^k:Nat)≤z+(6^(k/10):Nat)+1
      omega
    have b := peak hk (Nat.le_of_lt time) p
    change distance k d w<_ at b
    have pos : 0≤w := by unfold distance at b;omega
    rw [step,if_pos pos,Nat.add_sub_cancel] at eq
    by_cases upper : (d*6^k:Nat)≤w
    · apply fresh hk hd lim g time
      change (d*6^k:Nat)≤z+(6^(k/10):Nat)+1
      omega
    have below : w<(d*6^k:Nat) := by omega
    obtain ⟨j,x,low,tag,path⟩ := p below
    have h := belowDigit (k:=k) (d:=d) (by omega) (by omega : w.toNat<d*6^k)
    rw [show d*6^k-1-w.toNat=distance k d w by unfold distance;omega] at h
    intro next
    change z<(d*6^k:Nat) at next
    have move : distance k d z+R.s i+(d-1)=distance k d w+R.s (distance k d w) := by
      unfold distance at h ⊢
      omega
    change Track 0 (d-1) j x i (distance k d w) at path
    refine ⟨j,x,low,tag,?_⟩
    change Track 0 (d-1) j x (i+1) (distance k d z)
    apply Track.step path (by omega)
    have := residue (distance k d w)
    have := residue i
    unfold Six.phase;omega

theorem tail {k d K e V B : Nat} {y : Nat → Int} (hk : 259≤k) (hd : d=1 ∨ d=5)
    (he : e≤1) (par : d*6^k≤K+2) (lim : 6^k≤B) (g : Frame K e (d*6^k) V B y)
    (entry : y (6^k) = -1 ∨ (d*6^k:Nat)≤y (6^k)+(6^(k/10):Nat)+1) :
    ∀ t<6^k, (d*6^k:Nat)≤y t+(W (5*k-1):Nat) := by
  intro t ht
  have time := Nat.sub_le (6^k) t
  have p := portion hk hd he par lim g entry time
  rw [Nat.sub_sub_self (Nat.le_of_lt ht)] at p
  have b := peak hk time (p.resolve_left (by omega))
  unfold distance at b
  omega

end Classification.Six.Signed

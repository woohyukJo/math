import Classification.Seven.Rows.Defs
import Classification.Seven.Rows.Follow

namespace Classification.Seven.Rows
open Clock

/-- On the first two clocks of this suffix a negative state gains
    at least 5h−5, enough to leave a checkpoint if both are used. -/
private theorem recovery {h c b : Nat} {v : Nat → Int} (g : Flow h c v)
    (cases : (c=3 ∧ b=1) ∨ (c=4 ∧ b=3))
    (clean : ∀ i, b*7^(h-1)≤i → i<7^h → ¬Repeat h c i (v i)) :
    ∃ i x : Nat, i≤2 ∧ (i=2 → 2≤x) ∧ v (b*7^(h-1)+i)=(x:Int) := by
  let J := b*7^(h-1)
  have hh := g.big
  have big : 300*(h-1)+600<7^(h-1) := Reverse.growth R _ (by omega)
  have pow : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have bound : J+2<7^h := by
    have := Nat.mul_le_mul_right (7^(h-1)) (by omega : b≤3)
    unfold J;omega
  have gain (i : Nat) (lo : J≤i) (hi : i≤J+1) (neg : v i<0) :
      v i+(5*h:Nat)≤v (i+1)+5 := by
    have clk : R.s (i+1)≤5 := by
      have a : R.s J=b := by unfold J;rw [Early.scaled,R.small b (by change _<7;omega)]
      have q := R.addSmall J (i+1-J)
      rw [Nat.add_sub_of_le (by omega : J≤i+1)] at q
      omega
    have small : R.s (-1-v i).toNat≤h := by
      have := g.low i (by omega)
      have : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
      have : R.s (-1-v i).toNat≤6*(h/6) :=
        R.lowDigits (h/6) _ (by change _<7^(h/6);omega)
      omega
    have step := g.plain (by omega : i<7^h) (clean i lo (by omega))
    rw [trial,if_neg (by omega : ¬0≤v i)] at step
    change v (i+1)=v i+(6*h:Nat)+c-R.s (-1-v i).toNat-R.s (i+1) at step
    omega
  by_cases first : 0≤v J
  · exact ⟨0,(v J).toNat,by decide,by omega,(Int.toNat_of_nonneg first).symm⟩
  have one := gain J (Nat.le_refl _) (by omega) (by omega)
  by_cases second : 0≤v (J+1)
  · exact ⟨1,(v (J+1)).toNat,by decide,by omega,(Int.toNat_of_nonneg second).symm⟩
  have two := gain (J+1) (by omega) (Nat.le_refl _) (by omega)
  have := g.low J (by omega)
  have high : 2≤v (J+2) := by rw [show J+2=J+1+1 by omega];omega
  exact ⟨2,(v (J+2)).toNat,by decide,by omega,(Int.toNat_of_nonneg (by omega : 0≤v (J+2))).symm⟩

theorem fresh {h c b : Nat} {v : Nat → Int} (g : Flow h c v)
    (cases : (c=3 ∧ b=1) ∨ (c=4 ∧ b=3))
    (clean : ∀ i, b*7^(h-1)≤i → i<7^h → ¬Repeat h c i (v i)) :
    ∃ i, b*7^(h-1)≤i ∧ i≤7^h ∧ (((7-b)*7^(h-1):Nat):Int)≤v i := by
  let J := b*7^(h-1)
  let T := (7-b)*7^(h-1)
  have hh := g.big
  have pos : 49≤7^(h-1) := R.pow_mono (by omega : 2≤h-1)
  have size : 49≤T := Nat.le_trans pos (Nat.le_mul_of_pos_left _ (by omega))
  have full : J+T=7^h := by
    unfold J T
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : b≤7),← Nat.pow_succ',
      show (h-1).succ=h by omega]
  obtain ⟨i,x,time,high,eq⟩ := recovery g cases clean
  change v (J+i)=(x:Int) at eq
  have st := g.code (J+i) (by omega)
  rw [eq] at st
  have tag := st.tag (by omega)
  rw [Int.toNat_ofNat] at tag
  have balance : c+R.s 0=(c-b)+R.s J := by
    unfold J;rw [R.s_zero,Early.scaled,R.small b (by change _<7;omega)];omega
  have label : Tagged (c-b) 0 i x := Early.tagLift balance (by rw [Nat.zero_add];exact tag)
  have checkpoint : i+1≤x+(c-b) := by
    unfold Tagged phase at label
    omega
  have mode : Mode (c-b) := by unfold Mode;omega
  have align : 49 ∣ T := Early.div49 _ (by omega)
  obtain ⟨j,y,lim,hit,path⟩ := Seven.exit mode label align (by omega) checkpoint
  have clk : Early.clean b (7-b)=true := by
    rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨l,z,endAt,top,q⟩ := Early.lift (fun _ ht => Early.splitPrefix (h-1) clk ht)
    (by intro u _;rw [Nat.zero_add,R.s_zero,Nat.zero_add]) balance lim hit path
  rw [Nat.zero_add] at top q
  rw [full] at endAt
  have order : J+i≤l := q.order
  have out := follow g eq endAt (fun t lo hi => clean t (by change J≤t;omega) (by omega)) q
  exact ⟨l,by change J≤l;omega,endAt,by change (T:Int)≤v l;omega⟩

end Classification.Seven.Rows

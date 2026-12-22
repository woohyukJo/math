import Classification.Seven.Terminal.Defs

namespace Classification.Seven.Terminal

theorem height {l : Nat} (hl : 10000≤l) : 10000*l≤level l := by
  have grow : 300*(l-2)+600<7^(l-2) := Reverse.growth R _ (by omega)
  have eq : 7^l=7^(l-2)*7^2 := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 2≤l)]
  unfold level;omega

variable {l t y : Nat}

/-- Reflect about 6·7^l−1. The complementary suffix has at most
    l/60 base-seven places, and the leading digit is five. -/
private theorem digitBounds (hl : 10000≤l) (lo : 6*level l≤y+24)
    (hi : y≤6*level l+227*(6*l+4)) :
    6*l+5≤R.s y+l/10 ∧ R.s y≤6*l+5 := by
  have wide : 1800*l+24<7^(l/60) := by
    have g : 300*(l/60-4)+600<7^(l/60-4) := Reverse.growth R _ (by omega)
    have e : 7^(l/60)=7^(l/60-4)*7^4 := by
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 4≤l/60)]
    omega
  have := height hl
  unfold level at lo hi this
  let r := 6*7^l-1-y
  have short : r<7^(l/60) := by unfold r;omega
  have fit : r<7^l := Nat.lt_of_lt_of_le short (R.pow_mono (by omega : l/60≤l))
  have bound : R.s r≤6*(l/60) := R.lowDigits (l/60) _ short
  have cost : R.s (7^l-1-r)+R.s r=6*l := R.complement l r fit
  have split : R.s (5*7^l+(7^l-1-r))=R.s 5+R.s (7^l-1-r) :=
    R.prefixSum 5 l _ (by change _<7^l;omega)
  rw [show 5*7^l+(7^l-1-r)=y by unfold r;omega,R.small 5 (by decide)] at split
  omega

/-- The corrected residue y+1−t doubles under each update. -/
private theorem residueStep {v : Nat} (rule : v+(1+R.s t)=y+R.s y) :
    (2^t*(v+1+5*t))%6=(2^(t+1)*(y+1+5*(t+1)))%6 := by
  have := residue y
  have := residue t
  have eq : (v+1+5*t)%6=(2*(y+1+5*(t+1)))%6 := by omega
  rw [Nat.pow_succ,Nat.mul_assoc,← Nat.mul_mod_mod,eq,Nat.mul_mod_mod]

private theorem bounds (hl : 10000≤l) (len : t≤227) (lo : 6*level l≤y+24)
    (hi : y+t*(6*l+4)≤6*level l+227*(6*l+4)) :
    5*y+t*(29*l)≤5*finish t y ∧ finish t y≤y+t*(6*l+4) ∧
      (finish t y+1)%6=(2^t*(y+1+5*t))%6 := by
  induction t generalizing y with
  | zero => simp [finish]
  | succ t ih =>
    rw [Nat.succ_mul] at hi
    have dig := digitBounds hl lo (by omega)
    have clk : R.s t≤18 := R.lowDigits 3 _ (by change t<343;omega)
    have rule : next t y+(1+R.s t)=y+R.s y := by unfold next;omega
    obtain ⟨lower,upper,eq⟩ := ih (y:=next t y) (by omega) (by omega) (by omega)
    rw [finish,Nat.succ_mul t (29*l),Nat.succ_mul t (6*l+4)]
    exact ⟨by omega,by omega,eq.trans (residueStep rule)⟩

private theorem pairBounds (hl : 10000≤l) :
    (5*(6*level l-22)+227*(29*l)≤5*left (level l) ∧
      left (level l)≤6*level l-22+227*(6*l+4) ∧ left (level l)%6=1) ∧
    (5*(6*level l-24)+185*(29*l)≤5*right (level l) ∧
      right (level l)≤6*level l-24+185*(6*l+4) ∧ right (level l)%6=3) := by
  have := height hl
  obtain ⟨a,b,p⟩ := bounds (t:=227) (y:=6*level l-22) hl (by decide) (by omega) (by omega)
  obtain ⟨d,e,q⟩ := bounds (t:=185) (y:=6*level l-24) hl (by decide) (by omega) (by omega)
  rw [Nat.mul_mod,show 2^227%6=2 by decide] at p
  rw [Nat.mul_mod,show 2^185%6=2 by decide] at q
  exact ⟨⟨a,b,by unfold left;omega⟩,⟨d,e,by unfold right;omega⟩⟩

theorem separation {l : Nat} (hl : 10000≤l) :
    150*l≤post (level l) ∧ post (level l)≤400*l ∧
      left (level l)≤7*(level l) ∧ right (level l)≤7*(level l) := by
  have := height hl
  have := pairBounds hl
  have cost := digitBounds (y:=right (level l)) hl (by omega) (by omega)
  unfold post;omega

theorem postMod {l : Nat} (hl : 10000≤l) : post (level l)%6=1 := by
  have := (separation hl).1
  have := pairBounds hl
  have := residue (right (level l))
  unfold post at *;omega

end Classification.Seven.Terminal

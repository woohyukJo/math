import Quaternary.Stride.Choice
namespace Quaternary

def MeetD (d x y : Nat) := ∃ i j, iter (T d) i x=iter (T d) j y

theorem MeetD.symm {d x y : Nat} (e : MeetD d x y) : MeetD d y x := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨j,i,h.symm⟩

theorem MeetD.trans {d x y z : Nat} (p : MeetD d x y) (q : MeetD d y z) : MeetD d x z := by
  obtain ⟨i,j,p⟩ := p
  obtain ⟨u,v,q⟩ := q
  exact ⟨i+u,v+j,by rw [iter_add,iter_add (T d) v,p,← q,← iter_add,← iter_add,Nat.add_comm j u]⟩

theorem shifted (d x i : Nat) :
    (iter (T d) i x+d)%3 = (2^i*(x+d))%3 := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    have := digitMod (iter (T d) i x)
    rw [iter_succ',Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    unfold T at *
    omega

theorem MeetD.labels {d x y : Nat} (e : MeetD d x y) : x%3=d*2%3 ↔ y%3=d*2%3 := by
  obtain ⟨i,j,h⟩ := e
  have t := shifted d x i
  rw [h,shifted] at t
  have := powTwo (x+d) i
  have := powTwo (y+d) j
  omega

namespace Stride

theorem evenMod (d x i : Nat) (hi : i%2=0) : (iter (T d) i x+d)%3=(x+d)%3 := by
  rw [shifted]
  have e : 2^i=4^(i/2) := by rw [show 4=2^2 by decide,← Nat.pow_mul,show 2*(i/2)=i by omega]
  rw [e,Nat.mul_mod,powMod,Nat.one_mul,Nat.mod_mod]

def anchor (h P : Nat) := (16*P+5)*width h

theorem startResidue {h d P : Nat} (hh : 250≤h) (he : Bridge h d P) :
    (anchor h P+d)%3=1 := by
  have z := he.ordinary
  have := digitMod P
  have := powMod h
  have := linear h (by omega)
  unfold drift at *
  unfold anchor width
  rw [Nat.add_mod,Nat.mul_mod _ (4^h*4^h),Nat.mul_mod (4^h),powMod]
  omega

theorem endResidue {h d P : Nat} (hh : 250≤h) (he : Bridge h d P) (x : Nat) :
    ((16*P+16)*width h+x+d)%3=x%3 := by
  have z := he.final
  have := digitMod (16*P+16)
  have g := gridSize hh
  unfold width
  rw [Nat.add_mod,Nat.add_mod _ x,Nat.mul_mod _ (4^h*4^h),Nat.mul_mod (4^h),powMod]
  omega

theorem joinPair (r : Nat) {h d P : Nat} (hh : h=4^(scale r))
    (ha : 4^40≤scale r) (he : Bridge h d P) :
    iter (T d) (11*4^h+L h+1) (anchor h P) =
    iter (T d) (11*4^h+L h) (anchor h P+1) := by
  have := grows (scale r)
  have k : 250≤h := by omega
  have e : (11*4^h)%2=0 := by
    have := twice (by omega : 1≤h)
    omega
  obtain ⟨x,hx,l⟩ := chain ha hh he 0 (by omega) 11 (by decide)
  obtain ⟨y,hy,m⟩ := chain ha hh he 1 (by omega) 11 (by decide)
  rw [Nat.add_zero] at l
  have eq : 16*P+5+11=16*P+16 := by omega
  rw [eq] at l m
  change iter (T d) _ (anchor h P)=_ at l
  change iter (T d) _ (anchor h P+1)=_ at m
  have a := evenMod d (anchor h P) _ e
  have b := evenMod d (anchor h P+1) _ e
  rw [l,endResidue k he,startResidue k he] at a
  rw [m,endResidue k he] at b
  have := startResidue k he
  obtain ⟨c,u,t⟩ := localSync r hh rfl
  have z := t x hx (by omega)
  have w := t y hy (by omega)
  rw [if_pos a] at z
  rw [if_neg (by omega : ¬y%3=1),Nat.add_zero] at w
  have e' : width h=4^(2*h) := by unfold width;rw [Nat.two_mul,Nat.pow_add]
  have lim : c<4^(2*h) := by
    rw [← e']
    unfold width
    have p := twice (by omega : 1≤h)
    rw [p] at u
    exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_assoc,iter_add,iter_add (T d) (11*4^h) (L h),l,m,e',
    iter_prefix d (16*P+16) (2*h) (L h+1) x (by rw [he.final,z];exact lim),
    iter_prefix d (16*P+16) (2*h) (L h) y (by rw [he.final,w];exact lim),
    he.final,z,w]

end Stride
end Quaternary

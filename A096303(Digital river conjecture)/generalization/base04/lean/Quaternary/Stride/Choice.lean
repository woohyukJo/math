import Quaternary.Stride.Local
import Quaternary.Stride.Traverse
import Quaternary.Criterion
namespace Quaternary.Stride

structure Bridge (h d P : Nat) : Prop where
  positive : 0<P
  length : P<4^(2*drift h)
  ordinary : d+s P=drift h
  final : d+s (16*P+16)=D h

theorem bridge {h d : Nat} (hh : 250≤h) (hd : d<D h) : ∃ P, Bridge h d P := by
  have g := gridSize hh
  have t := twice (by omega : 1≤h)
  let n := D h-d
  let u := ones n
  let j := (L h+1)/3-1
  let P := u*4^j-1
  have z : n>0 := by unfold n;omega
  obtain ⟨a,b,c⟩ := ones_spec n
  change s u=n at a
  change u<4^n at b
  change n≤u at c
  have e : s (u-1)+1=n := by
    cases h' : n with
    | zero => omega
    | succ k =>
      unfold u
      rw [h',ones,Nat.add_sub_cancel,s_mul_four,(ones_spec k).1]
  have ji : 3*j=L h-2 := by unfold j;omega
  have m := grows j
  have r := Nat.le_mul_of_pos_left (4^j) (by omega : 0<u)
  have l : P+1=u*4^j := by unfold P;omega
  have y := block (u-1) j 0 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_zero,s_zero] at y
  change s P+0=_ at y
  refine ⟨P,by omega,?_,?_,?_⟩
  · have q := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide : 0<4) (n:=j))
    rw [← Nat.pow_add] at q
    have := powMono (a:=n+j) (b:=2*drift h) (by unfold n D drift at *;omega)
    unfold P;omega
  · unfold drift n D at *
    omega
  rw [show 16*P+16=4*(4*(P+1)) by omega,s_mul_four,s_mul_four,l]
  have o := s_prefix u j 0 (by omega)
  rw [Nat.add_zero,s_zero] at o
  unfold n at *
  omega

theorem middle {h d P : Nat} (hh : 250≤h) (he : Bridge h d P) (i : Nat) (hi : i<11) :
    ∃ b≤4, d+s (16*P+5+i)=4^h-3*h+b := by
  have t := s_prefix P 2 (5+i) (by change _<16;omega)
  rw [show P*4^2+(5+i)=16*P+5+i by omega] at t
  have z := he.ordinary
  have := linear h (by omega)
  have b := digitUnder (d:=4) (k:=1) (x:=5+i) (by decide) (by change _<16;omega)
  have c := s_eq (5+i)
  rw [small ((5+i)/4) (by omega)] at c
  unfold drift at z
  exact ⟨s (5+i)-2,by omega,by omega⟩

theorem chain {h d P a : Nat} (ha : 4^40≤a) (hh : h=4^a) (he : Bridge h d P)
    (x : Nat) (hx : 2*x≤7*h) (i : Nat) (hi : i≤11) :
    ∃ y, 2*y≤7*h ∧ iter (T d) (i*4^h) ((16*P+5)*width h+x)=(16*P+5+i)*width h+y := by
  induction i with
  | zero => exact ⟨x,hx,by simp [iter]⟩
  | succ i ih =>
    have := grows a
    obtain ⟨b,l,r⟩ := middle (by omega : 250≤h) he i hi
    obtain ⟨y,u,e⟩ := ih (by omega)
    obtain ⟨v,c,g⟩ := Ordinary.traverse ha hh r l u
    exact ⟨v,c,by rw [Nat.succ_mul,iter_add,e];exact g⟩
end Quaternary.Stride

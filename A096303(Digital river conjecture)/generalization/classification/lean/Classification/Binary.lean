import Classification.Core
import Classification.Rows
namespace Classification.Binary
open DR DR.Cand

theorem term2 (d x i : Nat) : term 2 d x i=iter (T d) i x :=
  term_eq (by decide : 2≤2) s2_zero s2_eq (f:=T d) (fun _ => rfl)
    (fun _ => rfl) (iter_succ' _) x i

theorem peel {p m d x : Nat} (hp : s2 p=d)
    (n : Nat) (inside : ∀ j<n, iter DR.step j (p*2^m+x)<(p+1)*2^m) :
    iter DR.step n (p*2^m+x)=p*2^m+term 2 d x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun j hj => inside j (by omega))
    have u := inside n (by omega)
    rw [e,Nat.succ_mul] at u
    rw [iter_succ',e,term,DR.step,Classification.step,digits_unique (by decide : 2≤2) s2_zero s2_eq,
        s2_prefix _ _ _ (by omega),hp]
    omega

theorem geometry (q : Nat) :
    10≤kk q ∧ 10*hh q+32≤AA q ∧ cc q+1+hh q=AA q ∧
    4*aa q+3+1=2^(cc q+1) ∧ third q=(4*aa q+3)*AA q*AA q ∧
    (4*aa q+3+1)*AA q*AA q=NN q+3*AA q^2 := by
  have k : 10≤kk q := by have := Ktow_ge q;unfold kk;omega
  have l : 10*kk q+32≤hh q := lin_le_pow _ k
  have r : 10*hh q+32≤AA q := lin_le_pow _ (by omega)
  have c : cc q+1+hh q=AA q := by unfold cc AA at *;omega
  refine ⟨k,r,c,?_,?_,?_⟩
  · have := Nat.two_pow_pos (cc q-1)
    rw [show cc q+1=2+(cc q-1) by omega,Nat.pow_add]
    unfold aa
    omega
  · unfold third NN
    rw [Nat.pow_two,Nat.mul_assoc (4*aa q+3),← Nat.add_mul]
  unfold NN
  rw [Nat.pow_two,Nat.mul_assoc (4*aa q+3+1),← Nat.add_mul]

theorem boundedPoint (q : Nat) (rev : RevBound 1 (kk q) (9*kk q/5)) :
    ∃ z, ∀ x, 0<x → x≤NN q → ∃ n, iter DR.step n x=z ∧
      ∀ j<n, iter DR.step j x<NN q+3*AA q^2 := by
  obtain ⟨k,r,c,t,e,w⟩ := geometry q
  obtain ⟨z,rows⟩ := lastRows (h:=hh q) (A:=AA q) k rfl rfl rev (by omega)
    (descent_one q) t c
  rw [← e,w] at rows
  refine ⟨z,?_⟩
  intro x hx hu
  obtain ⟨y,band,i,hit⟩ := two_intervals q rev x hx hu
  unfold InBand at band
  obtain ⟨eq,ins⟩ := rows y (by omega) (by omega)
  refine ⟨i+AA q,by rw [iter_add,hit,eq],?_⟩
  intro j hj
  by_cases b : i≤j
  · rw [show j=i+(j-i) by omega,iter_add,hit]
    exact ins _ (by omega)
  have h := ins 0 (by omega)
  rw [iter] at h
  have le : iter DR.step j x ≤ iter DR.step i x := by
    rw [show i=j+(i-j) by omega,iter_add]
    exact iter_mono 0 _ _
  omega

theorem blockSize (d n q : Nat) (hq : d+n≤q) :
    ∃ p m, s2 p=d ∧ (p+1)*2^m=NN q+3*AA q^2 ∧ p*2^m+n≤NN q := by
  obtain ⟨_,r,c,t,_,w⟩ := geometry q
  have h : q+1≤hh q := le_Ktow (q+1)
  let v := cc q+1-d
  let p := 2^d-1
  have ep : p+1=2^d := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have ev : d+v=cc q+1 := by unfold v;omega
  have span : 2^(v+2*hh q)=2^v*AA q^2 := by
    unfold AA
    rw [Nat.pow_add,Nat.mul_comm 2, Nat.pow_mul]
  have endEq : (p+1)*2^(v+2*hh q)=NN q+3*AA q^2 := by
    rw [ep,span,← Nat.mul_assoc,← Nat.pow_add,ev,← t,Nat.pow_two,← Nat.mul_assoc,w,Nat.pow_two]
  refine ⟨p,v+2*hh q,?_,endEq,?_⟩
  · have e := s2_compl d 0 (Nat.two_pow_pos d)
    rw [Nat.sub_zero,s2_zero] at e
    exact e
  have l := pow2_mono (by unfold v;omega : 2≤v)
  have b := Nat.mul_le_mul_right (AA q^2) l
  have f : AA q≤AA q^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.succ_mul,span] at endEq
  rw [span]
  omega

end Classification.Binary

namespace Classification
open DR DR.Cand Binary

theorem base2 (d : Nat) : Universal 2 d := by
  intro x y hx hy
  let q := d+x+y+2
  obtain ⟨p,m,hp,eq,l⟩ := blockSize d (x+y) q (by unfold q;omega)
  obtain ⟨z,g⟩ := boundedPoint q (special (d+x+y)).1
  have both (u : Nat) (hu : Permitted d u) (b : u≤x+y) :
      ∃ n, p*2^m+term 2 d u n=z := by
    have pos : 0<p*2^m+u := by
      by_cases a : p=0
      · rw [a,s2_zero] at hp;unfold Permitted at hu;omega
      have := Nat.mul_pos (by omega : 0<p) (Nat.two_pow_pos m)
      omega
    obtain ⟨n,r,s⟩ := g _ pos (by omega)
    rw [peel hp n (by rw [eq];exact s)] at r
    exact ⟨n,r⟩
  obtain ⟨i,a⟩ := both x hx (by omega)
  obtain ⟨j,b⟩ := both y hy (by omega)
  exact ⟨i,j,by omega⟩

end Classification

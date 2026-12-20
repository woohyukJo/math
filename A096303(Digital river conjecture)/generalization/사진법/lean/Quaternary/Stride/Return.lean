import Quaternary.Stride.Repair
namespace Quaternary.Stride

theorem recover {k p m : Nat} {f v : Nat → Nat} (hk : 1 ≤ k) (g : Guard k f)
    (hp : s (p+1) = s p+1) {start : Nat} (hs : Follows v start)
    (hc : 2*m = (p+1)*4^k) (ev : m%2=0)
    (j : Nat) (hj : 2*j < 3*k) (t : Nat) (hl : start ≤ t) (ht : t+j = m)
    (he : Fast t (v t)) (hb : 2*m ≤ v t + f j) :
    ∃ i, t ≤ i ∧ 2*i+1 < 2*m+4^k ∧ 2*i+1 ≤ v i ∧ Safe v t i := by
  have eq : 2*m = p*4^k+4^k := by rw [hc,Nat.succ_mul]
  induction j generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    exact carryEnd hk (by omega) ev (corner hp hs hl hc) g hs hl he hb
  | succ j ih =>
    have := powMono hk
    by_cases h : 2*t+1 ≤ v t
    · exact ⟨t,by omega,by omega,h,fun i h h' => by omega⟩
    have w := g.width (j+1) hj
    have d := leftDigits (p := p) (k := k) (t := v t) (by omega) (by omega)
    have a := leftDigits (p := p) (k := k) (t := 2*t+1) (by omega) (by omega)
    rw [← hc] at d a
    rw [show 2*m-1-(2*t+1)=2*j by omega,odd] at a
    have b := g.step j hj (2*m-1-v t) (by omega)
    have hn := g.width j (by omega)
    have E : 2*m + rho t ≤ F (v t)+1 + f j := by unfold F rho at *;omega
    have z : rho t ≤ F (v t)+1 := by omega
    obtain ⟨i,l,r,u,h⟩ := ih (by omega) (t+1) (by omega) (by omega)
      (fastStep hs hl he z) (by rw [hs t hl];omega)
    exact ⟨i,by omega,r,u,prepend z h⟩

theorem advanceCheckpoint {m d : Nat} (hd : d ≤ 3) (hm : 1≤m)
    {v : Nat → Nat} {start : Nat} (hs : Follows v start) (t : Nat) (hl : start ≤ t)
    (he : Fast t (v t)) (ht : 2*t+1 ≤ v t) (hv : v t < d*4^m) :
    ∃ i, t < i ∧ 2*i+1 < d*4^m ∧ 2*i+1 ≤ v i ∧ Safe v t i := by
  have ht' : 2*t+1 < v t := by unfold Fast at he;omega
  have hsafe : rho t ≤ F (v t)+1 := by have := s_le_self (2*t);unfold rho F;omega
  obtain ⟨k,p,lo,hi,r,w,hp,hs'⟩ := separate m d hd _ _ ht' hv
  have a := leftDigits lo hi
  rw [odd] at a
  have b := hs t hl
  by_cases h : 2*(t+1)+1 ≤ v (t+1)
  · by_cases e : 2*t+3<d*4^m
    · exact ⟨t+1,by omega,by omega,h,prepend hsafe (fun i l r => by omega)⟩
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ,← Nat.mul_assoc] at hv e
      omega
  have hk : 1 ≤ k := by unfold F at b;omega
  let M := (p+1)*L k
  have c : 2*M=(p+1)*4^k := by unfold M;rw [Nat.mul_left_comm,twice hk]
  have ev : M%2=0 := by unfold M;rw [Nat.mul_mod,evenL hk];simp
  rw [← c] at hi a r w
  let j := M-1-t
  rw [show 2*M-1-(2*t+1)=2*j by unfold j;omega] at a
  have e : 2*j < 3*k := by unfold j F at *;omega
  obtain ⟨f,g⟩ := guards k hk
  have inj : 2*M ≤ v (t+1)+f j := by
    have := g.inject j e
    unfold F rho at *
    omega
  obtain ⟨i,l,hc,z,h'⟩ := recover hk g hp hs c ev j e (t+1) (by omega)
    (by unfold j;omega) (fastStep hs hl he hsafe) inj
  exact ⟨i,by omega,by omega,z,prepend hsafe h'⟩

theorem diagonalReturn {m d : Nat} (hd : d ≤ 3) (hm : 1≤m)
    {v : Nat → Nat} {start : Nat} (hs : Follows v start) (t : Nat) (hl : start ≤ t)
    (he : Fast t (v t)) (ht : 2*t+1 ≤ v t) (hb : 2*t+1 < d*4^m) :
    ∃ i, t ≤ i ∧ 2*i+1 < d*4^m ∧ d*4^m ≤ v i ∧ Safe v t i := by
  by_cases h : d*4^m ≤ v t
  · exact ⟨t,by omega,hb,h,fun i l r => by omega⟩
  obtain ⟨i,l,r,u,w⟩ := advanceCheckpoint hd hm hs t hl he ht (by omega : v t < d*4^m)
  obtain ⟨j,a,b,c,g⟩ := diagonalReturn hd hm hs i (by omega) (fastEnd hs hl he w (by omega)) u r
  refine ⟨j,by omega,b,c,?_⟩
  intro z hz hz'
  by_cases e : z < i
  · exact w z hz e
  exact g z (by omega) hz'
termination_by d*4^m-t
decreasing_by omega

end Quaternary.Stride

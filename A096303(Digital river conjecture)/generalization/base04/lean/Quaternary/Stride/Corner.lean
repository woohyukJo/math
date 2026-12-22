import Quaternary.Stride.Guards
namespace Quaternary.Stride

def Fast (i x : Nat) := x%3=(2*i+2-2*(i%2))%3

def Follows (v : Nat → Nat) (l : Nat) := ∀ i, l ≤ i → v (i+1) = F (v i) + 1 - rho i

def Safe (v : Nat → Nat) (a b : Nat) :=
  ∀ t, a ≤ t → t < b → rho t ≤ F (v t)+1

theorem prepend {v : Nat → Nat} {t b : Nat} (h : rho t ≤ F (v t)+1)
    (hs : Safe v (t+1) b) : Safe v t b := by
  intro i hi hj
  by_cases he : i = t
  · exact he.symm ▸ h
  exact hs i (by omega) hj

theorem fastStep {v : Nat → Nat} {l i : Nat} (hs : Follows v l) (hi : l≤i)
    (he : Fast i (v i)) (h : rho i≤F (v i)+1) : Fast (i+1) (v (i+1)) := by
  have := digitMod (v i)
  have := rhoMod i
  unfold Fast at *
  rw [hs i hi]
  unfold F at *
  by_cases z : i%2=0
  · rw [z] at he
    rw [show (i+1)%2=1 by omega]
    omega
  rw [show i%2=1 by omega] at he
  rw [show (i+1)%2=0 by omega]
  omega

theorem fastEnd {v : Nat → Nat} {l i j : Nat} (hs : Follows v l) (hi : l≤i)
    (he : Fast i (v i)) (h : Safe v i j) (hj : i≤j) : Fast j (v j) := by
  induction j with
  | zero => rwa [show 0=i by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rwa [← e]
    exact fastStep hs (by omega) (ih (fun z a b => h z a (by omega)) (by omega)) (h _ (by omega) (by omega))

structure Corner (k m : Nat) (v : Nat → Nat) : Prop where
  left : ∀ j, 2*j+1 < 4^k → ∀ x, x < 4^k → v (m+j)+1+x=2*m →
    F x + s (2*j+1) ≤ 2*m+3*k →
    rho (m+j) ≤ F (v (m+j))+1 ∧ v (m+(j+1))+F x+s (2*j+1)=2*m+3*k
  right : ∀ j, 2*j+1 < 4^k → ∀ x, x < 4^k → v (m+j)=2*m+x → s (2*j+1) ≤ 2*m →
    rho (m+j) ≤ F (v (m+j))+1 ∧ v (m+(j+1))+s (2*j+1)=2*m+F x+2

theorem corner {k p l m : Nat} {v : Nat → Nat} (hp : s (p+1)=s p+1)
    (hs : Follows v l) (hl : l ≤ m) (hc : 2*m=(p+1)*4^k) : Corner k m v := by
  have clock (j : Nat) (hj : j<4^k) : s (2*m+j)=s p+1+s j := by
    rw [hc,s_prefix _ _ _ hj,hp]
  have eq : 2*m=p*4^k+4^k := by rw [hc,Nat.succ_mul]
  constructor
  · intro j hj x hx e h
    have d := leftDigits (p := p) (k := k) (t := v (m+j)) (by omega) (by omega)
    rw [← hc,show 2*m-1-v (m+j)=x by omega] at d
    have c := clock _ hj
    rw [show 2*m+(2*j+1)=2*(m+j)+1 by omega,odd] at c
    rw [← Nat.add_assoc,hs (m+j) (by omega)]
    unfold F at *
    omega
  intro j hj x hx e h
  have d := clock x hx
  rw [← e] at d
  have c := clock _ hj
  rw [show 2*m+(2*j+1)=2*(m+j)+1 by omega,odd] at c
  rw [← Nat.add_assoc,hs (m+j) (by omega)]
  unfold F at *
  omega

def Restored (k m : Nat) (v : Nat → Nat) (j : Nat) :=
  ∃ t, m+j ≤ t ∧ 2*t+1 < 2*m+4^k ∧ 2*t+1 ≤ v t ∧ Safe v (m+j) t

theorem prev {k m : Nat} {v : Nat → Nat} (j : Nat) (s : rho (m+j) ≤ F (v (m+j))+1)
    (r : Restored k m v (j+1)) : Restored k m v j := by
  obtain ⟨t,l,b,c,d⟩ := r
  rw [← Nat.add_assoc] at d
  exact ⟨t,by omega,b,c,prepend s d⟩

theorem doneAt {k m : Nat} {v : Nat → Nat} (j : Nat) (b : 2*j+1 < 4^k)
    (h : 2*(m+j)+1 ≤ v (m+j)) : Restored k m v j :=
  ⟨_,Nat.le_refl _,by omega,h,fun i l r => by omega⟩

open Base
theorem rightStep {k m : Nat} {v : Nat → Nat} (hc : Corner k m v)
    (hw : 64≤4^k) (hm : 64≤2*m) (j x y : Nat) (hj : 2*j+1<64) (hx : x<64)
    (h : x+ds x+2=y+ds (2*j+1)) (e : v (m+j)=2*m+x)
    (next : v (m+(j+1))=2*m+y → Restored k m v (j+1)) : Restored k m v j := by
  have := s_le_self (2*j+1)
  obtain ⟨a,b⟩ := hc.right j (by omega) x (by omega) e (by omega)
  rw [ds_eq,ds_eq] at h
  unfold F at b
  exact prev j a (next (by omega))

theorem rightThree {k m : Nat} {v : Nat → Nat} (hc : Corner k m v)
    (hw : 64≤4^k) (hm : 64≤2*m) (n : v (m+2)=2*m+3) : Restored k m v 2 := by
  apply rightStep hc hw hm 2 3 6 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 3 6 7 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 4 7 10 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 5 10 11 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 6 11 14 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 7 14 15 (by decide) (by decide) (by decide +kernel) n
  intro n
  apply rightStep hc hw hm 8 15 21 (by decide) (by decide) (by decide +kernel) n
  intro n
  change v (m+9)=2*m+21 at n
  exact doneAt 9 (by omega) (by omega)

end Quaternary.Stride

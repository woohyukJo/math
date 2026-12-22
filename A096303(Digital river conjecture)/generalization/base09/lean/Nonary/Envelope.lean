import Nonary.Kernel
namespace Nonary
open Base

def candidate (b i u d : Nat) := u-(u+8-((i+1-b)%8))%8-8*d

def stepCheck (b i u v : Nat) :=
  allN (fun d => let x := candidate b i u d
                 decide (x+ds x+b ≤ v+ds i)) 4

theorem stepCheck_ok {b i u v : Nat} (_hb : b ≤ 1)
    (hu : 80 ≤ u) (hu' : u ≤ 819) (ok : stepCheck b i u v=true)
    (x : Nat) (hx : x ≤ u) (r : x%8=(i+1-b)%8) :
    F x+b ≤ v+s i := by
  simp only [stepCheck,ds_eq] at ok
  unfold F
  have d : (u+8-((i+1-b)%8))%8=(u-x)%8 := by omega
  by_cases near : (u-x)/8 < 4
  · have t := of_decide_eq_true (allN_spec ok _ near)
    rw [show candidate b i u ((u-x)/8)=x by unfold candidate;omega] at t
    exact t
  have t := of_decide_eq_true (allN_spec ok 0 (by decide))
  have l := s_le_of_lt_pow 4 x (by change _<6561;omega)
  unfold candidate at t
  omega

def Envelope (b H a n L R : Nat) :=
  ∃ f : Nat → Nat, f a=L ∧ f (a+n)=R ∧
    ∀ i, a ≤ i → i < a+n → H ≤ f i ∧ f i ≤ 819 ∧ stepCheck b i (f i) (f (i+1))=true

def read (code i : Nat) := (code >>> (10*i))%1024

theorem fromTable (b H a n L R code : Nat)
    (l : read code 0=L) (r : read code n=R)
    (test : allN (fun j => decide (H ≤ read code j) && decide (read code j ≤ 819) &&
      stepCheck b (a+j) (read code j) (read code (j+1))) n=true) :
    Envelope b H a n L R := by
  refine ⟨fun i => read code (i-a),by simpa using l,by dsimp;rw [show a+n-a=n by omega];exact r,?_⟩
  intro i hi hu
  have h := allN_spec test (i-a) (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_of_le hi,
    show i-a+1=i+1-a by omega] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem join {H b a n m l r u : Nat}
    (p : Envelope b H a n l r) (q : Envelope b H (a+n) m r u) :
    Envelope b H a (n+m) l u := by
  obtain ⟨f,fa,fb,hf⟩ := p
  obtain ⟨g,ga,gb,hg⟩ := q
  rw [← fb] at ga
  refine ⟨fun i => if i ≤ a+n then f i else g i,by simp [fa],?_,?_⟩
  · dsimp only
    rw [← Nat.add_assoc]
    split
    · rw [show a+n+m=a+n by omega,ga] at gb
      rwa [show a+n+m=a+n by omega]
    exact gb
  intro i hi hu
  dsimp only
  by_cases h : i < a+n
  · rw [if_pos (by omega : i ≤ a+n),if_pos (by omega : i+1 ≤ a+n)]
    exact hf i hi h
  rw [if_neg (by omega : ¬i+1 ≤ a+n)]
  have t := hg i (by omega) (by omega)
  by_cases e : i=a+n
  · subst i
    rw [if_pos (by omega : a+n ≤ a+n),← ga]
    exact t
  rw [if_neg (by omega : ¬i ≤ a+n)]
  exact t

end Nonary

import Quaternary.Sets
import Quaternary.Stride.Core
namespace Quaternary.Stride
open Quaternary.Base

def Slow (i x : Nat) := x%3=(2*i+2*(i%2))%3
def eligible (mode i x : Nat) : Bool :=
  if mode=0 then true else if mode=1 then decide (x%3=(2*i+2*(i%2))%3) else decide (x<2*i+1)

/-- A set at every time, including all possible reinjections. -/
def Covers (H U mode b c a n : Nat) :=
  ∃ f : Nat → Nat → Prop,
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, x ≤ H → f i x) ∧
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, f i x → x ≤ U) ∧
    (∀ x, f (a+n) x → x ≤ H) ∧
    ∀ i, a ≤ i → i < a+n → ∀ x, f i x → eligible mode i x = true →
      f (i+1) (F x+b-(rho i+c))

def member (H U mask y : Nat) := decide (y ≤ H) || (decide (y ≤ U) && hasVal y 20 mask)

def testSet (H U mode b c i m t : Nat) :=
  let test := fun x => !eligible mode i x || member H U t (x+ds x+b-(ds (2*i)+c))
  allN (fun d => test (H-d)) 13 && checkVals test 20 m

theorem testSet_ok {H U mode b c i m t : Nat} (hH : H < 256) (hb : b ≤ 1)
    (ok : testSet H U mode b c i m t = true) {x : Nat} (hx : member H U m x = true) :
    eligible mode i x = true → member H U t (F x+b-(rho i+c)) = true := by
  intro el
  simp only [testSet,ds_eq,Bool.and_eq_true] at ok
  unfold F
  simp only [member,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  rcases hx with l | r
  · by_cases near : H-x < 13
    · have a := allN_spec ok.1 _ near
      rw [show H-(H-x)=x by omega,el] at a
      simpa [rho] using a
    have d := s_le_of_lt_pow 4 x (by change _ < 256; omega)
    simp only [member,Bool.or_eq_true,decide_eq_true_eq]
    omega
  have a := checkVals_ok ok.2 r.2
  rw [el] at a
  simpa [rho] using a

def SectionOK (H U mode b c a n l r : Nat) :=
  ∃ g : Nat → Nat, g a=l ∧ g (a+n)=r ∧
    ∀ i, a ≤ i → i < a+n → testSet H U mode b c i (g i) (g (i+1)) = true

theorem sectionPacked (H U mode b c a n l r code : Nat) (start : unpack 20 code 0=l)
    (finish : unpack 20 code n=r)
    (ok : allN (fun i => testSet H U mode b c (a+i) (unpack 20 code i) (unpack 20 code (i+1))) n = true) :
    SectionOK H U mode b c a n l r := by
  refine ⟨fun i => unpack 20 code (i-a),by simpa using start,by dsimp only; rw [show a+n-a=n by omega]; exact finish,?_⟩
  intro i hi hu
  have t := allN_spec ok (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi,show i-a+1=i+1-a by omega] at t

theorem joinSections {H U mode b c a n m l r u : Nat}
    (p : SectionOK H U mode b c a n l r) (q : SectionOK H U mode b c (a+n) m r u) :
    SectionOK H U mode b c a (n+m) l u := by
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

theorem sectionCovers {H U mode b c a n : Nat} (hu : H≤U) (hH : H < 256) (hb : b ≤ 1)
    (h : SectionOK H U mode b c a n 0 0) : Covers H U mode b c a n := by
  obtain ⟨g,_,e,t⟩ := h
  refine ⟨fun i x => member H U (g i) x = true,?_,?_,?_,?_⟩
  · intro i _ _ x hx
    simp [member,hx]
  · intro i _ _ x hx
    simp [member] at hx
    omega
  · intro x hx
    simp [member,e,hasVal] at hx
    omega
  · intro i hi hu x hx
    exact testSet_ok hH hb (t i hi hu) hx
end Quaternary.Stride

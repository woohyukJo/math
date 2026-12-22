import Quaternary.Kernel
namespace Quaternary
open Base

/-- Nine-bit lists. Digit zero terminates the list, the others encode value+1. -/
def hasVal (x : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, z => z != 0 && (z%512 == x+1 || hasVal x n (z/512))

def checkVals (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, z => z == 0 || (p (z%512-1) && checkVals p n (z/512))

theorem checkVals_ok {p : Nat → Bool} {n z : Nat} (h : checkVals p n z = true)
    {x : Nat} (hx : hasVal x n z = true) : p x = true := by
  induction n generalizing z with
  | zero => simp [hasVal] at hx
  | succ n ih =>
    simp only [checkVals,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [hasVal,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hx
    obtain ⟨a,b⟩ := h.resolve_left hx.1
    rcases hx.2 with e | t
    · rwa [e,Nat.add_sub_cancel] at a
    exact ih b t

def unpack (len code j : Nat) := (code >>> (9*len*j))%(2^(9*len))

/-- A set at every time, including all possible reinjections. -/
def Covers (H U b c a n : Nat) :=
  ∃ f : Nat → Nat → Prop,
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, x ≤ H → f i x) ∧
    (∀ i, a ≤ i → i ≤ a+n → ∀ x, f i x → x ≤ U) ∧
    (∀ x, f (a+n) x → x ≤ H) ∧
    ∀ i, a ≤ i → i < a+n → ∀ x, f i x →
      f (i+1) (F x+b-(s i+c))

def member (H mask y : Nat) := decide (y ≤ H) || (decide (y ≤ 276) && hasVal y 30 mask)

def testSet (H b c i m t : Nat) :=
  let test := fun x => member H t (x+ds x+b-(ds i+c))
  allN (fun d => test (H-d)) 13 && checkVals test 30 m

theorem testSet_ok {H b c i m t : Nat} (hH : H < 256) (hb : b ≤ 1)
    (ok : testSet H b c i m t = true) {x : Nat} (hx : member H m x = true) :
    member H t (F x+b-(s i+c)) = true := by
  simp only [testSet,ds_eq,Bool.and_eq_true] at ok
  unfold F
  simp only [member,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  rcases hx with l | r
  · by_cases near : H-x < 13
    · have a := allN_spec ok.1 _ near
      rwa [show H-(H-x)=x by omega] at a
    have d := s_le_of_lt_pow 4 x (by change _ < 256; omega)
    simp only [member,Bool.or_eq_true,decide_eq_true_eq]
    omega
  exact checkVals_ok ok.2 r.2

def SectionOK (H b c a n l r : Nat) :=
  ∃ g : Nat → Nat, g a=l ∧ g (a+n)=r ∧
    ∀ i, a ≤ i → i < a+n → testSet H b c i (g i) (g (i+1)) = true

theorem sectionPacked (H b c a n l r code : Nat) (start : unpack 30 code 0=l)
    (finish : unpack 30 code n=r)
    (ok : allN (fun i => testSet H b c (a+i) (unpack 30 code i) (unpack 30 code (i+1))) n = true) :
    SectionOK H b c a n l r := by
  refine ⟨fun i => unpack 30 code (i-a),by simpa using start,by dsimp only; rw [show a+n-a=n by omega]; exact finish,?_⟩
  intro i hi hu
  have t := allN_spec ok (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi,show i-a+1=i+1-a by omega] at t

theorem joinSections {H b c a n m l r u : Nat}
    (p : SectionOK H b c a n l r) (q : SectionOK H b c (a+n) m r u) :
    SectionOK H b c a (n+m) l u := by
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

theorem sectionCovers {H b c a n : Nat} (hH : H < 256) (hb : b ≤ 1)
    (h : SectionOK H b c a n 0 0) : Covers H 276 b c a n := by
  obtain ⟨g,_,e,t⟩ := h
  refine ⟨fun i x => member H (g i) x = true,?_,?_,?_,?_⟩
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
end Quaternary

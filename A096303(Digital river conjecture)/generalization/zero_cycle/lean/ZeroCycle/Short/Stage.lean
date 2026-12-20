import ZeroCycle.Short.Track
import ZeroCycle.Short.ReturnTheorem
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k N c M K e U : Nat} {y : Nat → Int}

theorem mainTrack {s : R.Setup k N c M K e U} (tr : TraceBounds s y) :
    R.Track k M U (fun i => (M:Int)-1-y (M+N-i)) := by
  have p := R.low
  have d := R.base
  have l := s.bounds
  have a := s.hc
  have eq := s.hm
  apply makeTrack tr _ (by omega) _ _ _ _ (by omega)
  · rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  · rw [Int.natCast_add]
    have g := R.digitPhase M
    rw [s.pc] at g
    have h := R.powPhase k
    rw [← s.hn] at h
    exact g.add h
  · intro i hi
    rw [eq,← Nat.succ_mul]
    exact R.pairedClock s.hn (by omega) _ (by omega)
  have h := R.powSum k
  rw [← s.hn] at h
  rwa [Nat.add_sub_cancel_left]

theorem outerTrack {s : R.Setup k N D M K e U} (tr : TraceBounds s y) :
    R.Track k M U (fun i => (M:Int)-1-y ((2*D+1)*N-i)) := by
  have p := R.low
  have d := R.base
  have l := s.bounds
  have eq := s.hm
  have q : (2*D+1)*N=2*M+N := by rw [Nat.succ_mul,Nat.mul_assoc,← eq]
  have lt : N<M := by
    have := Nat.mul_le_mul_right N p
    omega
  apply makeTrack tr _ (by omega) (by omega) _ _ _ (by omega)
  · have a := R.digitPhase M
    rw [s.pc] at a
    obtain ⟨m,u⟩ := a
    obtain ⟨n,e⟩ := R.powPhase k
    rw [← s.hn] at e
    exact ⟨m+m+n+1,by rw [Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_one];omega⟩
  · intro i hi
    exact R.pairedOuter s.hn i (by omega)
  have a : (2*D+1)*N-M=b^(k+1) := by rw [R.prefixPower k,← s.hn,← eq];omega
  rw [a,R.powSum]

variable (R)
def path (l x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => if i<l then x else R.F (path l x i)+1-R.s i

theorem pathStart (l x : Nat) : R.path l x l=x := by
  cases l with
  | zero => rfl
  | succ l => rw [path,if_pos (by omega)]

def Inside (v : Nat → Int) (M : Nat) (i : Nat) := 0≤v i ∧ v i<M

theorem force {d m l M : Nat} {v : Nat → Int} (eq : M=d*b^m) (hd : d≤D)
    (h : ∀ i, l≤i → i<M → Inside v M i → v (i+1)+R.s i=(R.F (v i).toNat:Int)+1)
    (ready : R.EqD (v l) l) (hl : l≤M) (hc : (l:Int)≤v l) :
    ∃ i, l≤i ∧ i≤M ∧ (M:Int)≤v i := by
  let w := R.path l (v l).toNat
  have f : R.Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have p : w l=(v l).toNat := R.pathStart _ _
  have a : R.EqD (w l) l := by
    rw [p,show ((v l).toNat:Int)=v l by omega]
    exact ready
  obtain ⟨j,u,r,g,safe⟩ := R.alignedReturn hd f l (by omega) a (by omega) (by omega : l≤d*b^m)
  by_cases ex : ∃ i, l≤i ∧ i≤M ∧ (M:Int)≤v i
  · exact ex
  have ub (i : Nat) (hi : l≤i) (hb : i≤M) : v i<M := by
    by_cases hx : (M:Int)≤v i
    · exact (ex ⟨i,hi,hb,hx⟩).elim
    omega
  have matchPath (i : Nat) (hi : l≤i) (hj : i≤j) : v i=w i := by
    induction hi with
    | refl => omega
    | @step i hi ih =>
      change l≤i at hi
      have t := ih (by omega)
      have c := h i hi (by omega) ⟨by omega,ub i hi (by omega)⟩
      rw [show (v i).toNat=w i by omega] at c
      have hstep := f i hi
      have hs := safe i hi hj
      change v (i+1)=w (i+1)
      omega
  exact ⟨j,u,by omega,by have := matchPath j u (by omega);omega⟩
end ZeroCycle.Short.Radix

import Classification.General.PreNearbyCount
import Classification.General.PreUnitLift

/-!
On an aligned block of length b^r, z(t) keeps only the contribution
from the high digits. Replacing F(t) by z(t) costs at most (b-1)r,
but the possible upward jumps of z are charged only once per block.
-/
namespace Classification.General.PreNearby

def z (b r t : Nat) := t+digits b (t/b^r)
def move (b : Nat) (a : Int) (t : Nat) := ((t:Int)+digits b t+a).toNat
def radius (b r : Nat) (a : Int) := (b-1)*r+2*a.natAbs+1
def pad (b r : Nat) (a : Int) (ys : List Nat) :=
  ys.flatMap fun y => (List.range (radius b r a)).map fun j => y+a.natAbs-j

variable {b r t u p : Nat} {a : Int} {ys : List Nat}

theorem padded (b r : Nat) (a : Int) (ys : List Nat) :
    (pad b r a ys).length = radius b r a*ys.length := by
  induction ys with
  | nil => simp [pad]
  | cons y ys ih =>
    simp only [pad,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem move_z (hb : 2 ≤ b) (bpow i : Nat) :
    i/b^bpow ≤ (i+1)/b^bpow ∧
    z b bpow (i+1)+i/b^bpow ≤ z b bpow i+1+(i+1)/b^bpow := by
  let q := i/b^bpow
  let n := (i+1)/b^bpow
  have le : q ≤ n := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < b))).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_succ i))
  have add := digits_add_le b q (n-q)
  rw [Nat.add_sub_of_le le] at add
  have := digits_le_value hb (n-q)
  unfold z
  unfold q n at *
  omega

theorem split (hb : 2 ≤ b) (r t : Nat) :
    digits b t = digits b (t/b^r)+digits b (t%b^r) := by
  have := digits_prefix hb (t/b^r) r _ (Nat.mod_lt t (Nat.pow_pos (by omega)))
  rwa [Nat.mul_comm (t/b^r),Nat.div_add_mod] at this

theorem inside (hb : 2 ≤ b) (mem : move b a t ∈ ys) (r : Nat) :
    z b r t ∈ pad b r a ys := by
  have small := digits_power_bound hb (Nat.mod_lt t (Nat.pow_pos (n:=r) (by omega : 0 < b)))
  have bits := split hb r t
  have lower : -a ≤ ↑a.natAbs := by simpa using Int.le_natAbs (a:=-a)
  have upper := Int.le_natAbs (a:=a)
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,List.mem_map.mpr ⟨move b a t+a.natAbs-z b r t,
    List.mem_range.mpr ?_,?_⟩⟩
  · unfold move z radius
    omega
  unfold move z
  omega

theorem quotient (hb : 2 ≤ b) (A T r : Nat) :
    (A+T)/b^r ≤ A/b^r+T/b^r+1 := by
  have pos := Nat.pow_pos (n:=r) (by omega : 0 < b)
  have low := Nat.mod_lt A pos
  have high := Nat.mod_lt T pos
  have := Nat.div_add_mod A (b^r)
  have := Nat.div_add_mod T (b^r)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul,Nat.succ_mul,Nat.add_mul,Nat.mul_comm (A/b^r),Nat.mul_comm (T/b^r)]
  omega

theorem price (hb : 2 ≤ b) (A T r : Nat) (a : Int) (ys : List Nat)
    (ht : A < b^p) :
    ∃ xs : List Nat,
      xs.length ≤ radius b r a*ys.length+T/b^r+(b-1)*p+1 ∧
      ∀ t, A ≤ t → t < A+T → move b a t ∈ ys → t ∈ xs := by
  obtain ⟨xs,size,cover⟩ := count (z b r) (fun i => i/b^r) (pad b r a ys)
    A T (move_z hb r)
  rw [padded] at size
  have start := digits_power_bound hb (Nat.lt_of_le_of_lt (Nat.div_le_self A (b^r)) ht)
  have := quotient hb A T r
  unfold z at size
  exact ⟨xs,by omega,fun t l u mem => cover t l u (inside hb mem r)⟩

end Classification.General.PreNearby

import Quaternary.Maximum
namespace Quaternary.Stride

def rho (i : Nat) := s (2*i)
def L (n : Nat) := 4^n/2

theorem twice {n : Nat} (h : 1≤n) : 2*L n=4^n := by
  cases n with
  | zero => omega
  | succ n => unfold L;rw [Nat.pow_succ];omega

theorem evenL {n : Nat} (h : 1≤n) : L n%2=0 := by
  cases n with
  | zero => omega
  | succ n => unfold L;rw [Nat.pow_succ];omega

theorem lenPos {n : Nat} (h : 1≤n) : 0<L n := by
  have := twice h
  have := grows n
  omega

theorem odd (i : Nat) : s (2*i+1)=rho i+1 := by
  unfold rho
  have h := s_eq (2*i+1)
  have t := s_eq (2*i)
  rw [show (2*i+1)/4=2*i/4 by omega] at h
  omega

theorem splitRho {n i : Nat} (hn : 1≤n) (hi : i<L n) (a : Nat) :
    rho (a*L n+i)=s a+rho i := by
  have q := twice hn
  unfold rho
  rw [Nat.mul_add,Nat.mul_left_comm 2 a,q,s_prefix a n _ (by omega)]

theorem comp {n i : Nat} (hn : 1≤n) (hi : i<L n) :
    rho (L n-1-i)+rho i=3*n-1 := by
  have e := twice hn
  have t := s_compl n (2*i) (by omega)
  rw [show 4^n-1-2*i=2*(L n-1-i)+1 by omega,odd] at t
  change _+rho i=_ at t
  omega

theorem rhoSmall (n i : Nat) (hi : i<4^n) : rho i ≤ 3*n+1 := by
  by_cases h : 2*i<4^n
  · have := s_le_of_lt_pow n (2*i) h
    unfold rho;omega
  have t := s_prefix 1 n (2*i-4^n) (by omega)
  rw [Nat.one_mul,show 4^n+(2*i-4^n)=2*i by omega,small 1 (by decide)] at t
  have := s_le_of_lt_pow n (2*i-4^n) (by omega)
  unfold rho;omega

theorem rhoMod (i : Nat) : rho i%3=(2*i)%3 := digitMod _

end Quaternary.Stride

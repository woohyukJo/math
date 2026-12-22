import Quaternary.Stride.Tail
import Quaternary.Stride.Base
namespace Quaternary.Stride

theorem shortClock {k K e T Q : Nat} (hk : 250 ≤ k) (he : e ≤ 1)
    (lo : 3*4^k-2 ≤ K) (hi : K ≤ 3*4^k) (ht : T ≤ U K) (ht' : 5*4^k < T)
    (sp : Spec k Q) {y : Nat → Int} (tr : Trace K e T y) (init : reduced K (y T))
    (chi : ∀ i≤T, Chi i (y i)) (t : Nat) (hl : 3*L k≤t) (hu : t≤4*L k) :
    Within (3*k-1) (y t-center k) := by
  let P := 4^k
  let M := 3*P
  have b := controlTrace hk he lo hi ht sp tr init
  have ub := fun i h => (b i h).2
  have lb := fun i h => (b i h).1
  have g := trackBounds hk (P := P) rfl (M := M) rfl lo hi he ht' sp.small tr chi ub lb
  have first := prepBound hk (P:=P) rfl lo hi he ht' tr chi lb
  have sh := sharpen sp (P := P) rfl hi (by omega) tr ub
  obtain ⟨H,X,J,sze⟩ := sizes k hk
  have second := secondExit sze hk rfl g (by
    rw [Nat.sub_zero];unfold M;omega) (by
    rw [Nat.sub_zero];unfold M;omega)
  have eq : 2*L k=P := twice (by omega)
  change (M:Int)-1-y (4*P-3*L k) ≤ X at second
  rw [show 4*P-3*L k=5*L k by omega] at second
  have l := tail sze hk (P := P) rfl rfl ht' tr second t hl hu
  have u := ub t (by omega)
  have := sp.bound
  unfold Within center
  exact ⟨l,by omega⟩

theorem prepare {k K e Q : Nat} (hk : 250 ≤ k) (he : e ≤ 1)
    (lo : 3*4^k-2 ≤ K) (hi : K ≤ 3*4^k) (sp : Spec k Q) (eq : (K+1)%3=(2*e)%3) : Prepared K e k := by
  have p := linear k (by omega)
  have a : 4^(k+2) ≤ W K := powMono (by omega)
  rw [Nat.pow_add] at a
  have b : 4^(2*K/27+1) ≤ U K := powMono (by omega)
  rw [Nat.pow_succ] at b
  change W K*4 ≤ U K at b
  let T := U K-W K
  have ht : 5*4^k < T := by unfold T;omega
  let t := offset k+U (3*k-1)
  have lt := twice (by omega : 1≤k)
  have ht' : t ≤4*L k := by
    have d : U (3*k-1) < 4^(k-1) := powStrict (by omega)
    have h : 4^(k-1)*4=4^k := by rw [← Nat.pow_succ,show (k-1).succ=k by omega]
    unfold t offset
    omega
  refine ⟨U K-t,by unfold T at *;change _=t+_;omega,?_⟩
  intro z hz cz
  let y := fun i => run K e i (U K-i) z
  have tr : Trace K e T y := by
    intro i hi'
    unfold y
    rw [show U K-i=1+(U K-(i+1)) by unfold T at *;omega,splitRun,run,run,Nat.add_zero]
  have init : reduced K (y T) := by
    unfold y
    rw [show U K-T=W K by unfold T;omega]
    exact initial _ _ (by omega) he z hz
  have chi (i : Nat) (hi : i≤T) : Chi i (y i) := by
    exact chiRun eq (by rw [show i+(U K-i)=U K by unfold T at *;omega];exact cz)
  have h := shortClock hk he lo hi (by unfold T;omega) ht sp tr init chi t
    (by unfold t offset;omega) ht'
  refine ⟨y t-center k,h,?_,by change y t=_;omega⟩
  have x := chi t (by omega)
  have ev := evenL (by omega : 1≤k)
  unfold Chi center
  unfold Chi at x
  have : t=3*L k+U (3*k-1) := rfl
  rw [show t%2=U (3*k-1)%2 by omega] at x
  omega

theorem preparation : Preparation := by
  intro r
  have h := scaleLower r
  obtain ⟨Q,sp⟩ := spec r
  rw [scale]
  have := linear (scale r) (by omega)
  exact ⟨prepare (by omega) (by decide) (by omega) (by omega) sp (by omega),
    prepare (by omega) (by decide) (by omega) (by omega) sp (by omega)⟩

theorem signed (r : Nat) :
    Collapse (3*scale r-1) 0 ∧ Collapse (3*scale (r+1)-2) 1 :=
  signedInduction base preparation r
end Quaternary.Stride

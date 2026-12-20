import Quinary.Two
import Quinary.Base
namespace Quinary

theorem tail {k K e M P T : Nat} (hk : 750 ≤ k) (hp : P=5^k) (hm : M=4*P)
    (hK : M-1 ≤ K) (hu : K ≤ M) (he : e ≤ 1) (ht : P ≤ T)
    {y : Nat → Int} (tr : Trace K e T y)
    (near : (M:Int)-1-y P = M ∨ (M:Int)-1-y P ≤ ((80*k)^3 : Nat))
    (t : Nat) (hl : t < P) : -((W (4*k-1)):Int) ≤ y t-M := by
  obtain ⟨H,V,fw,hb,hle,hw,hv,_⟩ := window k hk
  obtain ⟨f,hf⟩ := fw 3
  let w := fun j => ((M:Int)-1-y (P-j)).toNat
  have b (j : Nat) (hj : j ≤ P) : f j (w j) ∨ (j=0 ∧ y P = -1) := by
    induction j with
    | zero =>
      rcases near with n|n
      · exact Or.inr ⟨rfl,by omega⟩
      exact Or.inl ((hf 0 (by omega)).1 _ (by unfold w; rw [Nat.sub_zero];omega))
    | succ j ih =>
      apply Or.inl
      let i := P-(j+1)
      have hi : i+1=P-j := by unfold i; omega
      have hj' : i < P := by unfold i; omega
      have hs := tr i (by omega)
      rw [hi] at hs
      have c := s_compl k j (by omega)
      rw [show 5^k-1-j=i by unfold i; omega] at c
      have a := hf j (by omega)
      have d := hf (j+1) (by omega)
      change f (j+1) ((M:Int)-1-y i).toNat
      rw [hs]
      unfold update
      rcases ih (by omega) with r|⟨e',u⟩
      · have z := a.2.1 _ r
        have g := a.2.2 _ r
        unfold w at z g
        rw [if_pos (by omega : 0 ≤ y (P-j))]
        by_cases l : (y (P-j)).toNat < M
        · have e' := (doubleBlock k ((M:Int)-1-y (P-j)).toNat (by omega)).1
          rw [show 4*5^k-1-((M:Int)-1-y (P-j)).toNat=(y (P-j)).toNat by omega] at e'
          unfold F at g
          exact (show f (j+1) ((M:Int)-1-(y (P-j)+s (y (P-j)).toNat-s i)).toNat from by
            rw [show ((M:Int)-1-(y (P-j)+s (y (P-j)).toNat-s i)).toNat = F ((M:Int)-1-y (P-j)).toNat+0-(s j+3) by unfold F;omega]
            exact g)
        apply d.1; omega
      have l := s_le_of_lt_pow (k+1) (i+e) (by rw [Nat.pow_succ];omega)
      rw [e'] at d
      rw [e',Nat.sub_zero,u,if_neg (by decide),show (-1-(-1:Int)).toNat=0 by decide,s_zero]
      apply d.1; omega
  have r := (b (P-t) (by omega)).resolve_right (by omega)
  have u := (hf (P-t) (by omega)).2.1 _ r
  unfold w at u
  rw [show P-(P-t)=t by omega] at u
  omega

theorem shortClock {k K e T Q : Nat} (hk : 750 ≤ k) (he : e ≤ 1)
    (lo : 4*5^k-1 ≤ K) (hi : K ≤ 4*5^k) (ht : T ≤ U K) (ht' : 9*5^k < T)
    (sp : Spec k Q) {y : Nat → Int} (tr : Trace K e T y) (init : reduced K (y T))
    (t : Nat) (hl : t < 5^k) :
    Within (4*k-1) (y t-center k) := by
  let P := 5^k
  let M := 4*P
  have b := controlTrace hk he lo hi ht sp tr init
  have ub := fun i h => (b i h).2
  have lb := fun i h => (b i h).1
  have f := trackBounds hk (P := P) rfl (M := M) rfl lo hi he (Or.inr rfl) ht' sp.small tr ub lb
  have g := trackBounds hk (P := P) rfl (M := M) rfl lo hi he (Or.inl rfl) ht' sp.small tr ub lb
  have first := firstExit hk rfl f
  have sh := sharpen sp (P := P) rfl hi (by omega) tr ub
  change (M:Int)-1-y (9*P-M) = M ∨ 40*((M:Int)-1-y (9*P-M)) ≤ 39*(M:Int) at first
  rw [show 9*P-M=5*P by unfold M; omega] at first
  have second := secondExit hk rfl g (by rw [Nat.sub_zero]; exact first) (by
    change -1-43*(k:Int) ≤ (M:Int)-1-y (5*P-0)
    rw [Nat.sub_zero]
    unfold M; omega)
  change (M:Int)-1-y (5*P-M)=M ∨ (M:Int)-1-y (5*P-M) ≤ ((80*k)^3 : Nat) at second
  rw [show 5*P-M=P by unfold M; omega] at second
  have l := tail hk (P := P) rfl rfl lo hi he (by omega) tr second t hl
  have u := ub t (by omega)
  have := sp.bound
  unfold Within center
  exact ⟨l,by omega⟩

theorem prepare {k K e Q : Nat} (hk : 750 ≤ k) (he : e ≤ 1)
    (lo : 4*5^k-1 ≤ K) (hi : K ≤ 4*5^k) (sp : Spec k Q) : Prepared K e k := by
  have p := linear k (by omega)
  have a : 5^(k+2) ≤ W K := powMono (by omega)
  rw [Nat.pow_add] at a
  have b : 5^(K/18+1) ≤ U K := powMono (by omega)
  rw [Nat.pow_succ] at b
  change W K*5 ≤ U K at b
  let T := U K-W K
  have ht : 9*5^k < T := by unfold T;omega
  let t := offset k+U (4*k-1)
  have ht' : t < 5^k := by
    have d : U (4*k-1) < 5^(k-1) := powStrict (by omega)
    have h : 5^(k-1)*5=5^k := by rw [← Nat.pow_succ,show (k-1).succ=k by omega]
    unfold t offset
    omega
  refine ⟨U K-t,by unfold T at *;change _=t+_;omega,?_⟩
  intro z hz
  let y := fun i => run K e i (U K-i) z
  have tr : Trace K e T y := by
    intro i hi'
    unfold y
    rw [show U K-i=1+(U K-(i+1)) by unfold T at *;omega,splitRun,run,run,Nat.add_zero]
  have init : reduced K (y T) := by
    unfold y
    rw [show U K-T=W K by unfold T;omega]
    exact initial _ _ (by omega) he z hz
  have h := shortClock hk he lo hi (by unfold T;omega) ht sp tr init t ht'
  exact ⟨y t-center k,h,by change y t=_;omega⟩

theorem preparation : Preparation := by
  intro r
  have h := scaleLower r
  obtain ⟨Q,sp⟩ := spec r
  rw [scale]
  exact ⟨prepare (by omega) (by decide) (by omega) (by omega) sp,
    prepare (by omega) (by decide) (by omega) (by omega) sp⟩

theorem signed (r : Nat) :
    Collapse (4*scale r-1) 0 ∧ Collapse (4*scale (r+1)) 1 :=
  signedInduction base preparation r
end Quinary

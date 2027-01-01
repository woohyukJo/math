import Classification.General.RadixTower
import Classification.General.PreMiss

/-! A uniform early exit forbids any later negative output from a sufficiently high start. A two-digit tracking witness is another sufficient condition. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

variable {allow : Int → Prop}

def Protect (b f : Nat) (allow : Int → Prop) :=
  ∃ H : Nat, ∀ {p : Int} {x : Nat → Int}, allow p → Chart.Normal b f ⟨0,x 0⟩ p →
    (H : Int)≤x 0 → (∀ j, 0≤x j → x (j+1)=Chart.positive b f j (x j).toNat) →
    ∀ n, 0≤x n

theorem protect_of_early (hb : 2≤b)
    (early : Classification.General.Launch.Early b f allow) : Protect b f allow := by
  obtain ⟨I,M,N,_,all⟩ := early
  refine ⟨M,?_⟩
  intro p x ok tag high step n
  apply Int.le_of_not_gt;intro neg
  let y := fun i => if i≤n then x i else (-1:Int)
  have start : y 0=x 0 := if_pos (Nat.zero_le _)
  obtain ⟨R,fit⟩ := fin_bound (fun i : Fin (n+1) => (x i).toNat)
  have upper := pow_grows hb (N+R)
  have below (i : Nat) (_ : 0≤i) (_ : i≤b^(N+R)) : y i<↑(b^(N+R):Nat) := by
    unfold y
    split
    · rename_i le
      have : (x i).toNat≤R := fit ⟨i,by omega⟩
      omega
    omega
  have next (i : Nat) (_ : 0≤i) (_ : i<b^(N+R)) (live : 0≤y i) :
      y (i+1)=Chart.positive b f i (y i).toNat := by
    have lt : i<n := by
      unfold y at live
      split at live
      · apply Nat.lt_of_le_of_ne (by omega)
        exact fun e => by subst i;omega
      omega
    unfold y at live ⊢
    rw [if_pos (show i≤n by omega)] at live
    rw [if_pos (show i+1≤n from lt),if_pos (show i≤n by omega)]
    exact step i live
  have bad := (all (N+R) (by omega) 0 y (Nat.zero_le I) (by omega) (.inl (by omega))
    ⟨p,ok,by rwa [start]⟩ below next).1
  omega

theorem protect_of_tracking (hb : 128≤b) (cost : -(↑(b/4:Nat):Int)≤A)
    (lo : A≤↑f) (hi : f≤b) (track : ∀ p, allow p → ∃ U, WideTrack.Good b A p U) :
    Protect b f allow := by
  refine ⟨WideTrack.buffer b,?_⟩
  intro p x ok norm large step n
  obtain ⟨_,good⟩ := track p ok
  exact (PreSurvive.finite (hi:=n) hb cost lo (by omega) good (Nat.zero_le _) large norm
    (fun j _ _ => step j) n (Nat.zero_le _) (Nat.le_refl _)).1

end Classification.General.Radix

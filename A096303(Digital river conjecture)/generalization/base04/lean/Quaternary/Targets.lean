import Quaternary.Induction
import Quaternary.Blocks
import Quaternary.Last
namespace Quaternary

def post (h : Nat) (y : Int) := iter (T (drift h)) (4^h) (point h (4^h) y)

theorem hits {h : Nat} (hh : 250 ≤ h) (last : LastBounds h)
    (hc : Collapse (3*h) 1) :
    ∃ out : Nat → Nat, ∀ y, Band h y →
      post h y < 4^(2*h+2) ∧ ∃ i < 3, post h y = out i := by
  obtain ⟨v,hv⟩ := hc
  refine ⟨fun i => point h 0 (v i),?_⟩
  intro y hy
  have a := linear h (by omega)
  have ht := firstStep h (by omega) y hy.1 hy.2.1
  have ha : U (3*h) ≤ 4^h-1 := by
    have hp : U (3*h) < 4^h := powStrict (by omega)
    omega
  have hw : W (3*h) < 4^h := powStrict (by omega)
  have hl := last y hy
  let u := U (3*h)
  let n := 4^h-1-u
  have he : u+n=4^h-1 := Nat.add_sub_of_le ha
  let z := run (3*h) 1 u n (firstUpdate h y)
  have hz : Within (3*h) z := hl u (by omega) ha
  have step1 := realize h (by omega) u n (by omega) (firstUpdate h y)
    (by intro i hi hi';rw [he];have b := hl i (by change u ≤ i;omega) (by omega)
        unfold Within at b
        dsimp only
        omega)
  rw [he] at step1
  obtain ⟨hn,lo,up⟩ := beginRun (k := h) (by omega) hz
  have step2 := rowRun h (by omega) u 0 (by rw [Nat.zero_add];exact hn) z lo up
  have ez : post h y = point h 0 (run (3*h) 1 0 u z) := by
    unfold post
    conv => lhs; arg 2; rw [show 4^h=n+u+1 by omega]
    rw [iter,ht,iter_add,step1]
    exact step2.1
  obtain ⟨i,hi,hj⟩ := hv z hz
  refine ⟨?_,i,hi,?_⟩
  · rw [ez]
    have := step2.2
    have b := Nat.le_mul_of_pos_left (4^h) (by omega : 0 < 4^h)
    unfold point
    rw [show 2*h+2 = h+h+2 by omega,Nat.pow_add,Nat.pow_add,Nat.sub_zero,
      Nat.add_mul,Nat.mul_assoc]
    omega
  rw [ez]
  exact congrArg (point h 0) hj

theorem iterInject (c n x y : Nat)
    (he : iter (T c) n x % 3 = iter (T c) n y % 3) : x%3 = y%3 := by
  induction n generalizing x y with
  | zero => exact he
  | succ n ih =>
    have := ih (T c x) (T c y) he
    have := digitMod x
    have := digitMod y
    unfold T at *
    omega

theorem atAnchor (h j : Nat) : point h (4^h) j = 5*width h+j := by
  unfold point width
  rw [Nat.sub_self,Nat.add_zero,Nat.mul_assoc]
  omega

theorem distinct (h i j : Nat) (hi : i<3) (hj : j<3) (e : post h i = post h j) : i=j := by
  unfold post at e
  rw [atAnchor,atAnchor] at e
  have := iterInject (drift h) (4^h) (5*width h+i) (5*width h+j) (by rw [e])
  omega

theorem coverTargets {h : Nat} (hh : 250 ≤ h) (last : LastBounds h) (hc : Collapse (3*h) 1)
    (y : Int) (hy : Band h y) :
    post h y < 4^(2*h+2) ∧ ∃ j : Nat, j<3 ∧ post h y = post h j := by
  obtain ⟨out,t⟩ := hits hh last hc
  have a := linear h (by omega)
  have pick (j : Nat) (hj : j<3) := (t j (by unfold Band;omega)).2
  obtain ⟨b,i,hi,e⟩ := t y hy
  obtain ⟨u,hu,eu⟩ := pick 0 (by decide)
  obtain ⟨v,hv,ev⟩ := pick 1 (by decide)
  obtain ⟨w,hw,ew⟩ := pick 2 (by decide)
  have uv : u ≠ v := by
    intro h'
    have := distinct h 0 1 (by decide) (by decide) (by rw [eu,ev,h'])
    omega
  have uw : u ≠ w := by
    intro h'
    have := distinct h 0 2 (by decide) (by decide) (by rw [eu,ew,h'])
    omega
  have vw : v ≠ w := by
    intro h'
    have := distinct h 1 2 (by decide) (by decide) (by rw [ev,ew,h'])
    omega
  refine ⟨b,?_⟩
  rcases (show i=u ∨ i=v ∨ i=w by omega) with h'|h'|h'
  · exact ⟨0,by decide,by rw [e,eu,h']⟩
  · exact ⟨1,by decide,by rw [e,ev,h']⟩
  exact ⟨2,by decide,by rw [e,ew,h']⟩

end Quaternary

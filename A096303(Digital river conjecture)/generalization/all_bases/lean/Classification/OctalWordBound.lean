import Classification.OctalFloors

namespace Classification.Octal.Envelope

variable {a k H : Nat}

/-- The last possible five-place prefix of digit sum one starts at
    prefix 4096. -/
theorem prefixCost {t : Nat} (lo : 4097≤t) (hi : t<8^5) : 2≤O.s t := by
  have e : O.s t=O.s (t/4096)+O.s (t%4096) := O.splitDigit t 4
  rw [O.small (t/4096) (by change _<8;omega)] at e
  by_cases h : t/4096=1
  · have := O.s_pos (t%4096) (by omega);omega
  omega

theorem obtainFloor (ha : a=1 ∨ a=2) (hk : 10≤k) :
    ∃ p W V, 2*p+1≤k ∧ 7*k≤W ∧ V<8^p ∧
      ∀ d, Bound a (a-1) d (8^(k-5)) W V W := by
  by_cases small : k≤20
  · exact ⟨4,140,1206,by omega,by omega,by decide,fun _ =>
      extendPower (by omega : 4≤k-5) (weak ha)⟩
  let u := (k-15)/2
  have h : 3≤u ∧ 2*u+10≤k-5 ∧ k≤2*u+16 := by unfold u;omega
  have g := growth u h.1
  refine ⟨u+5,8^u,2*8^(u+4),by omega,?_,O.double (by omega : u+4<u+5),
    longFloor ha h.1 h.2.1⟩
  have : 7*k≤21*u+112 := by omega
  omega

def Waiting (a k H : Nat) := Delay a a 0 H (8^k) (4097*8^(k-5))

theorem upperWord (ha : a=1 ∨ a=2) (hk : 10≤k) (start : H≤8^k)
    (wait : Waiting a k H) :
    Bound a a 0 (8^k) H (2*8^k-8193) (8^k+7*k) := by
  obtain ⟨p,W,V,g,low,high,small⟩ := obtainFloor ha hk
  have u : 2*8^p<8^k := O.double (show p<k by omega)
  have big : 8^5≤8^k := O.pow_mono (by omega : 5≤k)
  have len : 8^(k-(k-5))=8^5 := by rw [show k-(k-5)=5 by omega]
  have charge (t : Nat) (lo : 4097≤t) (lim : t<8^(k-(k-5))) :
      a+1≤a-1+0+O.s t := by
    rw [len] at lim
    have := prefixCost lo lim
    omega
  have cap : ∀ ⦃i j x y⦄, j≤8^k → x≤H → Tagged a a 0 i x → Track a 0 i x j y → y≤8^k+V :=
    fun _ _ _ _ time hx tag path =>
      peak ha (Nat.le_refl _) (Nat.sub_le _ _) (by rw [len];decide) start low wait charge
        small time hx tag path
  intro i j x y time hx tag path
  have b := cap time hx tag path
  refine ⟨by omega,?_⟩
  intro eq;subst j
  apply drain (W:=7*k) (by omega) cap _ hx tag path
  intro t v z early late top above step
  have := lastDigits early (show 8^k≤t+8^p by omega)
  by_cases below : v<8^k
  · have : O.s v≤7*k := O.lowDigits k v below
    omega
  have d : O.s (v-8^k)≤7*p := O.lowDigits p _ (by change _<8^p;omega)
  have sub := O.subadd (8^k) (v-8^k)
  rw [Nat.add_sub_of_le (by omega : 8^k≤v),show O.s (8^k)=1 from O.powSum k] at sub
  omega

end Classification.Octal.Envelope

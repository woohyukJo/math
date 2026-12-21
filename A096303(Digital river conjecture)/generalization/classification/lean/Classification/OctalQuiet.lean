import Classification.OctalGateDelay
namespace Classification.Octal.GateBound
open Clock Ascend Speed Envelope

/-- The central interval of repeat indices to be excluded. -/
def Quiet (h a u : Nat) :=
  ∀ i, 8^(h-1)+2≤i → i<late h 2 → ¬RepeatAt h (a+2) u i

def Sparse (h : Nat) := ∀ c u i r w, Setup O h c u → i+1<8^h →
    Run O h c u i r w → w<0 → 8*(O.s (i+1)+O.s (i+2)+2)≤7*h →
    (∃ z, Run O h c u (i+1) r z ∧ 0≤z) ∨
    (∃ z, Run O h c u (i+2) r z ∧ (7*h:Nat)≤4*z)

theorem sparsity : ∃ L, ∀ h≥L, Sparse h := recoverTwo O

variable {h a c u i j x y n v r : Nat}

/-- At the last step of a nonnegative comparison, either a repeat
    occurred earlier or the output coordinate reads the exact offset. -/
theorem readEnd (s : Setup O h c u) (run : Run O h c u i r x)
    (hit : Passes O h c u n v) (path : Path c i x j y) (endAt : j=8^h)
    (hi : i<j) (small : trial O h c i x<((8^h:Nat):Int))
    (quiet : ∀ k, i<k → k<j → ¬RepeatAt h c u k) :
    v+1+y=8^h := by
  induction path generalizing r with
  | refl => omega
  | @step k b z t w eq rest ih =>
    have ok := (safe O s.large (fits O s) s.init run (by change k<8^h;omega)).1
    have e : trial O h c k b=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    have time := rest.order
    by_cases done : k+1=t
    · have same : z=w := by
        cases rest with
        | refl => rfl
        | step _ p => have := p.order;omega
      have out := lateCross O (fits O s) run ok (done.trans endAt) (by omega) small
      have f := crossUnique O hit.2.2.2.1 out
      rw [e] at f small
      change v=(((8^h:Nat):Int)-1-z).toNat at f
      omega
    have next : Run O h c u (k+1) r z := by rw [← e];exact .advance run ok small
    have range : k+1<t := by omega
    have cap : trial O h c (k+1) z<((8^h:Nat):Int) := by
      by_cases good : trial O h c (k+1) z<((8^h:Nat):Int)
      · exact good
      exact False.elim (quiet (k+1) (by omega) range ⟨r,z,next,by omega⟩)
    exact ih next endAt range cap (fun l g => quiet l (by omega))

theorem readyPositive (s : Scene h a 2 u) (hi : i<8^h) (p : Run O h (a+2) u i r x) :
    ∃ t y, Run O h (a+2) u i t (y:Nat) ∧ trial O h (a+2) i y<((8^h:Nat):Int) := by
  by_cases good : trial O h (a+2) i x<((8^h:Nat):Int)
  · exact ⟨r,x,p,good⟩
  have big : (8^h:Nat)≤trial O h (a+2) i x := by omega
  obtain ⟨t,y,cap,q⟩ := reset s ⟨r,x,p,big⟩ hi
  have := s.height
  have := s.cycle
  have g : 300*h+600<8^h := Reverse.growth O h (by omega)
  have low : O.s y≤7*h := O.lowDigits h _ (by change y<8^h;omega)
  refine ⟨t+1,y,q,?_⟩
  rw [trial,if_pos (by omega),Int.toNat_ofNat]
  omega

theorem chooseStart (s : Scene h a 2 u) (recover : Sparse h) (quiet : Quiet h a u)
    (noLate : ∀ k, late h 2≤k → k<8^h → ¬RepeatAt h (a+2) u k) :
    ∃ t r x, t≤2 ∧ Run O h (a+2) u (8^(h-1)+t) r (x:Nat) ∧
      trial O h (a+2) (8^(h-1)+t) x<((8^h:Nat):Int) ∧
      ∀ k, 8^(h-1)+t<k → k<8^h → ¬RepeatAt h (a+2) u k := by
  let Q := 8^(h-1)
  have hh := s.height
  have big : 64≤Q := O.pow_mono (by omega : 2≤h-1)
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have none (k : Nat) (l : Q+2≤k) (g : k<8^h) : ¬RepeatAt h (a+2) u k := by
    by_cases b : k<late h 2
    · exact quiet k l b
    exact noLate k (by omega) g
  have pos : ∃ t r x, t≤2 ∧ Run O h (a+2) u (Q+t) r (x:Nat) ∧
      ∀ k, Q+t<k → k<8^h → ¬RepeatAt h (a+2) u k := by
    by_cases rep : RepeatAt h (a+2) u (Q+1)
    · obtain ⟨t,x,_,p⟩ := reset s rep (by omega)
      exact ⟨1,t+1,x,by decide,p,fun k h => none k h⟩
    obtain ⟨r,_,w,p⟩ := visit O s.setup (show Q<O.b^h by change Q<8^h;omega)
    by_cases ge : 0≤w
    · refine ⟨0,r,w.toNat,by decide,?_,?_⟩
      · rw [Int.toNat_of_nonneg ge];exact p
      intro k l g
      by_cases e : k=Q+1
      · rw [e];exact rep
      exact none k (by omega) g
    have cost : 8*(O.s (Q+1)+O.s (Q+2)+2)≤7*h := by
      have e (t : Nat) (low : t≤2) : O.s (Q+t)=1+t := by
        rw [prefixDigits (Nat.dvd_refl (8^(h-1))) (show t<Q by omega),
          show O.s Q=1 from O.powSum _,O.small t (by change t<8;omega)]
      rw [e 1 (by decide),e 2 (by decide)];omega
    rcases recover _ _ _ _ _ s.setup (by omega) p (by omega) cost with ⟨z,b,l⟩|⟨z,b,l⟩
    · exact ⟨1,r,z.toNat,by decide,by rw [Int.toNat_of_nonneg l];exact b,fun k h => none k h⟩
    exact ⟨2,r,z.toNat,by decide,by rw [Int.toNat_of_nonneg (by omega : 0≤z)];exact b,
      fun k h => none k (by omega)⟩
  obtain ⟨t,r,x,l,p,endBound⟩ := pos
  obtain ⟨m,y,b,c⟩ := readyPositive s (by omega) p
  exact ⟨t,m,y,l,b,c,endBound⟩

end Classification.Octal.GateBound

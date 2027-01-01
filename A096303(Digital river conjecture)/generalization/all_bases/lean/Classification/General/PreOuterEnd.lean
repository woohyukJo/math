import Classification.General.PreOuterTrace

/-! After the final hit word the reset parameter no longer occurs. An ordinary suffix is determined by its starting mark. -/
namespace Classification.General.Physical.Pre.Outer
open PreLong Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}
variable {a : Int} {wds : Nat → Nat → Nat}

def next (b : Nat) (a : Int) (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => (Chart.positive b a t (next b a v t)).toNat

def later (b H g d : Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => next b ((g:Int)-d-(k+1)) (later b H g d v k) (b^H)

theorem replay (path : ExactPortion b A 0 (b^H) x) :
    next b A (x 0) (b^H) = x (b^H) := by
  suffices all : ∀ t ≤ b^H, next b A (x 0) t = x t from all _ (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro; rfl
  | succ t ih =>
    intro le
    rw [next,ih (by omega),← path t (Nat.zero_le _) le,Int.toNat_ofNat]

def finish (b H g d k : Nat) (y : Int) :=
  later b H g d (y+↑(b^H:Nat)).toNat k

def images (b H g : Nat) (ys : List Int) :=
  (List.range b).flatMap fun d =>
    (List.range b).flatMap fun k => ys.map (finish b H g d k)

theorem length (b H g : Nat) (ys : List Int) :
    (images b H g ys).length=b*(b*ys.length) := by
  have flat (k : Nat) (f : Nat → List Nat) (m : Nat) (all : ∀ j, (f j).length=m) :
      ((List.range k).flatMap f).length=k*m := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,
        List.flatMap_singleton,all,Nat.succ_mul]
  exact flat b _ _ (fun d => flat b _ _ (by intro;rw [List.length_map]))

theorem output (R : Cost b H) (run : Run b H g L n A allow wds)
    (last : Last b H g n C A wds d s) (bound : n+2 ≤ b) (k : Nat) (le : d+2+k ≤ n) :
    let v := wds (d+2) (b^H)
    let f := (b-1)*H+b
    let w := wds (d+2+k) (b^H)
    w = later b H g d v k ∧ w < pivotHeight b H ∧
    (b^H ≤ v+2*f → b^H ≤ w+2^k*(2*f)) := by
  have hb := R.base
  have pos := R.positive
  have enough : s < b^H := by
    have clock := last.before
    have eq := full R
    have big := Nat.pow_pos (n:=H-1) (by omega : 0 < b)
    have := Nat.mul_le_mul_right (b^(H-1)) (by omega : b-3-d ≤ b-1)
    omega
  induction k with
  | zero =>
    dsimp only [Nat.add_zero,later,Nat.pow_zero,Nat.one_mul]
    exact ⟨rfl,(last.tail _ enough (Nat.le_refl _)).2,fun h => by simpa only [Nat.one_mul] using h⟩
  | succ k ih =>
    obtain ⟨same,_,low⟩ := ih (by omega)
    let j := d+2+(k+1)
    have idx : d+2 < j := by unfold j;omega
    have nextStart : wds j 0 = wds (d+2+k) (b^H) :=
      run.join (d+2+k) (by omega)
    have ord := (run.word j le).ordinary (s:=0) (Nat.le_refl _)
      (fun t _ lt => last.rest j idx le t (Nat.le_of_lt lt))
    refine ⟨?_,last.rest j idx le _ (Nat.le_refl _),?_⟩
    · rw [later,← same,← nextStart]
      have out := replay ord
      rw [show (g:Int)+2-↑j=(g:Int)-↑d-↑(k+1:Nat) by unfold j;omega] at out
      exact out.symm
    intro initial
    let F := 2^k*(2*((b-1)*H+b))
    have size : (b-1)*H+b ≤ F := by
      have := Nat.le_mul_of_pos_left (2*((b-1)*H+b)) (Nat.pow_pos (n:=k) (by decide : 0 < 2))
      unfold F; omega
    have start : b^H ≤ wds j 0+F := by rw [nextStart];exact low initial
    have done := retain hb (by unfold j;omega : -↑b ≤ (g:Int)+2-j)
      (Nat.zero_le _) (Nat.le_refl _) ord size start (R.bound F size)
    rw [Nat.pow_succ',Nat.mul_assoc 2]
    exact Nat.le_trans done (Nat.add_le_add_left (show F+F/100 ≤ 2*F by omega) _)

end Classification.General.Physical.Pre.Outer

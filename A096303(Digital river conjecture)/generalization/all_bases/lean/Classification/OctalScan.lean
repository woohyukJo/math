import Classification.OctalEnvelope
import Classification.OctalShift
namespace Classification.Octal.Envelope

attribute [local irreducible] run

variable {a c i j q H V W n x y : Nat}

/-- Running the checker from time zero also certifies every suffix,
    since the previous phase is multiplication by four modulo seven. -/
theorem suffix (checked : test a c H V W=true)
    (tag : octLabel q=(if a=1 then 3 else 1)) (lim : q<7) (time : i≤4096) :
    ∃ b, run c H V W (4096-i) i q b=true := by
  induction i generalizing q with
  | zero =>
    rw [test,List.all_eq_true] at checked
    refine ⟨H,checked q ?_⟩
    unfold octLabel at tag
    by_cases e : a=1
    · rw [if_pos e] at tag ⊢
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      split at tag <;> first | omega | (split at tag <;> omega)
    rw [if_neg e] at tag ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at tag <;> first | omega | (split at tag <;> omega)
  | succ i ih =>
    let prev := 4*q%7
    have e : 2*prev%7=q := by unfold prev;omega
    have old : octLabel prev=octLabel q := by
      have t := table8.stable ⟨prev,by unfold prev;omega⟩
      change octLabel (2*prev%7)=octLabel prev at t
      rw [e] at t;exact t.symm
    obtain ⟨b,g⟩ := ih (old.trans tag) (by unfold prev;omega) (by omega)
    rw [show 4096-i=4096-(i+1)+1 by omega,run,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

theorem follow (checked : test a c H V W=true) (hV : H≤V) (lim : V<8192)
    (time : j≤4096) (hx : x≤H) (tag : Tagged a c 0 i x)
    (path : Track c 0 i x j y) :
    ∃ b, run c H V W (4096-j) j (phase c 0 j y) b=true ∧
      y≤max H b ∧ (i<j → y≤b) := by
  induction path with
  | start =>
    obtain ⟨b,g⟩ := suffix checked tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨b,g,t,_⟩ := ih (by omega)
    rw [show 4096-k=4096-(k+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
    have top := boundStepSpec (H:=H) (v:=b) (by omega) t
      (by omega : k<4096) (q:=phase c 0 k v) rfl (y:=w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _),fun _ => top⟩

theorem sound (checked : test a c H V W=true) (hV : H≤V) (wV : W≤V) (lim : V<8192)
    (time : j≤4096) (hx : x≤H) (tag : Tagged a c 0 i x)
    (path : Track c 0 i x j y) :
    y≤V ∧ (j=4096 → i<j → y≤W) := by
  obtain ⟨b,g,top,last⟩ := follow checked hV lim time hx tag path
  by_cases e : j=4096
  · rw [show 4096-j=0 by omega,run,decide_eq_true_eq] at g
    exact ⟨by omega,fun _ u => Nat.le_trans (last u) g⟩
  rw [show 4096-j=4096-(j+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨by omega,by omega⟩

theorem terminal (ha : a=1 ∨ a=2) : Bound a a 0 4096 120 8191 4095 := by
  have g : test a a 120 8191 4095=true := by
    rcases ha with rfl|rfl
    · exact fast.1
    exact fast.2
  intro i j x y time hx tag path
  have b := sound g (by decide) (by decide) (by decide) time hx tag path
  refine ⟨b.1,?_⟩
  intro e
  by_cases u : i<j
  · exact b.2 e u
  have := path.time
  rw [path.same (by omega)];omega

theorem weak (ha : a=1 ∨ a=2) (d : Nat) :
    Bound a (a-1) d 4096 140 1206 140 := by
  have g : test a (a-1) 140 1200 133=true := by
    rcases ha with rfl|rfl
    · exact slow.1
    exact slow.2
  intro i j x y time hx tag path
  by_cases small : y<d%7
  · omega
  have h := path.time
  by_cases same : i=j
  · rw [path.same same.symm];omega
  rw [← Nat.zero_add d] at path tag
  obtain ⟨le,p⟩ := shiftPath (by omega) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := sound g (by decide) (by decide) (by decide) time (by omega) tag p
  exact ⟨by omega,fun e => by have := b.2 e (by omega);omega⟩

end Classification.Octal.Envelope

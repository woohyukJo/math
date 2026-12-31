import Classification.General.ExitRequests

/-!
A small divide-and-conquer audit of the relation between requests and
signed words. The search at a leaf is local to a base. Soundness does
not assume that the input lists are sorted or that any key is unique.
-/
namespace Classification.General.ExitEval

def localMatch (js : List Job) (u : Request) :=
  u.center || js.any (usable u.row u.g u.price)

def divide : Nat → Nat → List Request → List Job → Bool
  | 0, _, us, js => us.all (localMatch js)
  | n+1, start, us, js =>
    let cut := start+2^n
    divide n start (us.filter (fun u => u.row.b < cut)) (js.filter (fun j => j.b < cut)) &&
    divide n cut (us.filter (fun u => cut ≤ u.row.b)) (js.filter (fun j => cut ≤ j.b))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 9000 in
theorem partition_ok : divide 7 0 (commons ++ more) roster = true := by
  rw [divide, Bool.and_eq_true]
  constructor <;> rw [divide, Bool.and_eq_true]
  all_goals constructor <;> rw [divide, Bool.and_eq_true]
  all_goals constructor
  all_goals decide +kernel

theorem divide_sound {n first : Nat} {us : List Request} {js : List Job} {u : Request}
    (ok : divide n first us js = true) (mem : u ∈ us) (sub : ∀ j ∈ js, j ∈ roster) :
    u.covered = true := by
  induction n generalizing first us js with
  | zero =>
    rw [divide] at ok
    have h := List.all_eq_true.mp ok _ mem
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp h with center|found
    · exact .inl center
    obtain ⟨j,hj,valid⟩ := List.any_eq_true.mp found
    exact .inr (List.find?_isSome.mpr ⟨j,sub _ hj,valid⟩)
  | succ n ih =>
    rw [divide,Bool.and_eq_true] at ok
    by_cases left : u.row.b < first+2^n
    · exact ih ok.1 (List.mem_filter.mpr ⟨mem,decide_eq_true left⟩)
        (fun j h => sub j (List.mem_filter.mp h).1)
    exact ih ok.2 (List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.le_of_not_lt left)⟩)
      (fun j h => sub j (List.mem_filter.mp h).1)

theorem keys_of_partition (tested : divide 7 0 (commons ++ more) roster = true) :
    allCovered = true :=
  List.all_eq_true.mpr (fun _ mem => divide_sound tested mem (fun _ h => h))

theorem keys : allCovered = true := keys_of_partition partition_ok

end Classification.General.ExitEval

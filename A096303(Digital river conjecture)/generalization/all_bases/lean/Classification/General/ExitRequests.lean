import Classification.General.ExitApply
import Classification.General.ExitInputs

/-!
The common request is made on each group. An extra request at the
floor is made only for a needed successor of width one strictly below
the common price. The twenty requests using the centered method have
their own explicit keys.
-/
namespace Classification.General.ExitEval

open Physical Physical.Post GroupTiming

structure Request where
  row : Obstruction.Row
  g : Nat
  price : Int

def common (r : Obstruction.Row) (D : Requests.Data) (g : Nat) : Request :=
  ⟨r,g,D.C⟩

def special (r : Obstruction.Row) (D : Requests.Data) (i : Nat) : Request :=
  ⟨r,next r i,localFloor D (next r i)⟩

def commons := rows.flatMap fun u => (List.range u.1.groups).map (common u.1 u.2)

def extra (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  needed r i && postWidth D (next r i) == 1 && !(localFloor D (next r i) == D.C)

def more := rows.flatMap fun u =>
  ((List.range u.1.groups).filter (extra u.1 u.2)).map (special u.1 u.2)

def centered : List (Nat × Nat × Nat × Int) :=
  [(12,1,0,1),(14,1,0,1),(14,1,1,1),(16,7,1,1),(18,1,6,1),
   (18,1,6,2),(19,2,0,1),(49,16,0,-3),(52,17,0,-3),(52,17,1,-4),
   (64,21,0,-5),(64,21,1,-5),(78,7,0,-1),(78,7,1,-1),(80,1,0,0),
   (90,5,0,-1),(94,11,0,-1),(94,11,1,-1),(109,4,0,-2),(115,2,0,0)]

def Request.center (u : Request) :=
  centered.contains (u.row.b,u.row.x,u.g,u.price)

def Request.word (u : Request) := roster.find? (usable u.row u.g u.price)

def Request.covered (u : Request) := u.center || u.word.isSome

def allCovered := (commons ++ more).all Request.covered

set_option maxRecDepth 8000 in
theorem sizes :
    commons.length = 1278 ∧ more.length = 405 ∧
    (commons.filter Request.center).length = 15 ∧
    (more.filter Request.center).length = 5 ∧
    roster.length = 1277 ∧ (roster.map (fun J => J.ell/J.groups)).sum = 5185 := by
  decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data} {i g I : Nat} {u : Request}

theorem common_mem (mem : (r,D) ∈ rows) (lt : g < r.groups) : common r D g ∈ commons :=
  List.mem_flatMap.mpr ⟨(r,D),mem,List.mem_map.mpr ⟨g,List.mem_range.mpr lt,rfl⟩⟩

theorem special_mem (mem : (r,D) ∈ rows) (lt : i < r.groups)
    (use : needed r i = true) (width : postWidth D (next r i) = 1)
    (ne : localFloor D (next r i) ≠ D.C) : special r D i ∈ more := by
  have low : extra r D i = true := by simp [extra,use,width,ne]
  exact List.mem_flatMap.mpr ⟨(r,D),mem,List.mem_map.mpr
    ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr lt,low⟩,rfl⟩⟩

/-- The signed cases stop at the beginning of the last cell. Only
the twenty centered cases still ask for the entire early comparison. -/
def Request.Input (u : Request) (I : Nat) : Prop :=
  if u.center then ByClock u.row.b u.price (Matched.Group u.row u.g) I
  else ∀ J, u.word = some J → ∃ M N, Prefix u.row u.g u.price J I M N

theorem Request.Input.by_clock (src : u.Input I) (hr : u.row ∈ Obstruction.rows)
    (mem : u ∈ commons ++ more) (keys : allCovered = true) (tests : roster.all test = true) :
    ByClock u.row.b u.price (Matched.Group u.row u.g) I := by
  have found : u.covered = true := List.all_eq_true.mp keys u mem
  unfold Request.Input at src
  split at src
  · exact src
  rename_i no
  obtain ⟨J,hit⟩ := Option.isSome_iff_exists.mp
    ((Bool.or_eq_true_iff.mp found).resolve_left no)
  obtain ⟨M,N,pre⟩ := src J hit
  exact pre.early hr (List.find?_some hit)
    (List.all_eq_true.mp tests J (List.mem_of_find?_eq_some hit))

end Classification.General.ExitEval

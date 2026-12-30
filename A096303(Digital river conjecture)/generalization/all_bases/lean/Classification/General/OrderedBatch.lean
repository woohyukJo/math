import Classification.General.OrderedCheck
import Classification.General.RequestsData

/-!
The finite obligations for OrderedCharge. A job contains only the row
key, period and three integer parameters. Any method of producing the
potentials must still supply a proof of the same Boolean check.
-/

namespace Classification.General.OrderedCharge.Batch

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  p : Nat
  M : Nat
  j : Nat

/-- OrderedCharge reads only the base, representative and period. -/
def Job.row (a : Job) : Obstruction.Row := ⟨a.b, a.x, a.ell, 0, ⟨[], []⟩⟩

def Job.table (a : Job) (H : Nat → Nat → Nat) : Data :=
  ⟨a.p, a.M, if a.M ≤ 5 then 4 else 5, 1000000, H⟩

def Certified (a : Job) := ∃ H, check a.row (a.table H) a.j = true
def Verified (jobs : List Job) := ∀ a ∈ jobs, Certified a

theorem empty : Verified [] := by simp [Verified]

theorem cons {a : Job} {jobs : List Job} (head : Certified a) (tail : Verified jobs) :
    Verified (a :: jobs) := by
  intro job mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact head
  · exact tail job m

theorem append {xs ys : List Job} (x : Verified xs) (y : Verified ys) : Verified (xs ++ ys) := by
  intro a mem
  rcases List.mem_append.mp mem with h | h
  · exact x a h
  · exact y a h

/-- A direct row stores one nonnegative integer per phase, with a
    24-bit field for each digit in increasing order from the low end. -/
def packed (data : List (Nat × Nat)) (d w : Nat) :=
  (((data.find? fun entry => entry.1 == d).getD (0,0)).2 >>> (24*w)) % 16777216

theorem direct {a : Job} {jobs : List Job} (data : List (Nat × Nat))
    (ok : check a.row (a.table (packed data)) a.j = true) (tail : Verified jobs) :
    Verified (a :: jobs) := cons ⟨_, ok⟩ tail

abbrev Record := Obstruction.Row × Requests.Data

def fits (u : Record) (a : Job) : Bool :=
  let r := u.1
  let d := u.2
  a.b == r.b && a.x == r.x && a.ell == r.ell && d.b == r.b && d.x == r.x &&
    d.speed.length == r.groups && d.speed.all (fun v => decide (v + a.j ≤ a.p + 1))

def aligned (rs : List Record) (jobs : List Job) :=
  rs.length == jobs.length && (rs.zip jobs).all (fun p => fits p.1 p.2)

def Speeds (r : Obstruction.Row) (d : Requests.Data) : Prop :=
  ∀ g < r.groups, ∀ c : Int, LinePortion.Realizes r.b c 1 (Matched.Group r g) →
    (d.speed[g]?.getD 0 : Int) ≤ c

theorem Certified.speeds {a : Job} (cert : Certified a) {r : Obstruction.Row}
    {d : Requests.Data} (hr : r ∈ Obstruction.rows) (fit : fits (r, d) a = true) :
    Speeds r d := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨hb, hx⟩, hℓ⟩, _⟩, _⟩, span⟩, all⟩ := fit
  obtain ⟨H, ok⟩ := cert
  have test : check r (a.table H) a.j = true := by
    simpa only [check, Job.row, hb, hx, hℓ] using ok
  intro g hg c line
  have idx : g < d.speed.length := by rwa [span]
  have le := all _ (List.getElem_mem idx)
  have bound := checked_lower hr test line
  change (a.p : Int) - a.j + 1 ≤ c at bound
  rw [List.getElem?_eq_getElem idx]
  simp only [Option.getD_some]
  omega

theorem of_aligned {rs : List Record} {jobs : List Job}
    (ok : aligned rs jobs = true) (proved : Verified jobs)
    {r : Obstruction.Row} {d : Requests.Data}
    (hr : r ∈ Obstruction.rows) (pair : (r,d) ∈ rs) : Speeds r d := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq] at ok
  have hit : (r,d) ∈ (rs.zip jobs).map Prod.fst := by
    rwa [List.map_fst_zip (Nat.le_of_eq ok.1)]
  obtain ⟨⟨u, a⟩, mem, eq⟩ := List.mem_map.mp hit
  change u = (r,d) at eq
  subst u
  have listed : a ∈ jobs := by
    rw [← List.map_snd_zip (Nat.le_of_eq ok.1.symm)]
    exact List.mem_map.mpr ⟨((r,d),a), mem, rfl⟩
  exact (proved a listed).speeds hr (List.all_eq_true.mp ok.2 _ mem)

theorem row_mem {r : Obstruction.Row} {d : Requests.Data}
    (mem : (r,d) ∈ Requests.records) : r ∈ Obstruction.rows := by
  rw [← Requests.records_rows]
  exact List.mem_map.mpr ⟨(r,d), mem, rfl⟩

end Classification.General.OrderedCharge.Batch

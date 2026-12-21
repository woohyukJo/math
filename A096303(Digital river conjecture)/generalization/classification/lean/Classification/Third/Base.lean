import Classification.OctalOne

namespace Classification.Octal.Third
open Ascend Envelope

private def Avoid (i x : Nat) :=
  ∀ C, 64 ∣ C → C≤512 → ∀ t v, t≤C → Path 1 i x t v → v<C

/-- Possible predecessors of an endpoint above 140. Only the bits
    with indices in [lo,hi) are used. -/
private structure Row where
  lo : Nat
  hi : Nat
  mask : Nat

private def marked (b : Row) (x : Nat) :=
  decide (b.lo≤x) && decide (x<b.hi) && ((b.mask >>> (x-b.lo))%2==1)

/-- The least checkpoint still available at clock i is
    64 * ceil(i/64). -/
private def cap (i : Nat) := 64*((i+63)/64)

private def terminal (b : Row) :=
  (List.range' 141 371).all fun x =>
    !(octLabel (Envelope.phase 1 0 512 x)==3) || marked b x

/-- An input below 512 can increase by at most 22 and at a clock
    below 512 it can decrease by at most 20. -/
private def test (i : Nat) (b c : Row) :=
  decide (c.hi≤c.lo) ||
    (List.range' (c.lo-22) (min (cap i) (c.hi+20)-(c.lo-22))).all fun x =>
      !marked c (x+dig x+1-dig i) || marked b x

private def valid : Nat → Row → List Row → Bool
  | i,b,[] => decide (140<b.lo) && (i==512) && terminal b
  | i,b,c::tail =>
    decide (140<b.lo) && decide (i<512) && test i b c && valid (i+1) c tail

variable {i x y n : Nat} {b c : Row} {tail : List Row}

private theorem ceiling (hi : i≤512) (avoid : Avoid i x) : x<cap i := by
  have g := avoid (64*((i+63)/64)) (Nat.dvd_mul_right _ _) (by omega)
    i x (by omega) (.refl _ _)
  unfold cap;omega

private theorem backward (hi : i<512) (small : x<cap i)
    (step : y+O.s i=x+O.s x+1) (g : test i b c=true)
    (bad : marked c y=true) : marked b x=true := by
  have lim : x<512 := by unfold cap at small;omega
  have a : O.s x≤21 := O.lowDigits 3 _ lim
  have w : O.s i≤21 := O.lowDigits 3 _ hi
  have bounds := bad
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at bounds
  rw [test,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  have check := (g.resolve_left (by omega)) x (List.mem_range'_1.mpr (by omega))
  rw [← digEq x (by omega),← digEq i (by omega),
    show x+O.s x+1-O.s i=y by omega,bad] at check
  exact check

private theorem locate (g : valid n b tail=true) (lo : n≤i) (hi : i≤512) :
    ∃ r rows, valid i r rows=true := by
  induction tail generalizing n b with
  | nil =>
    have h := g
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rw [show i=n by omega]
    exact ⟨b,[],g⟩
  | cons c rows ih =>
    by_cases e : i=n
    · rw [e];exact ⟨b,c::rows,g⟩
    rw [valid,Bool.and_eq_true] at g
    exact ih g.2 (by omega)

private theorem trace {j : Nat} (path : Path 1 i x j y) (time : j=512)
    (tag : Tagged 1 1 0 j y) (avoid : Avoid i x) (high : 140<y)
    (g : valid i b tail=true) : marked b x=true := by
  induction path generalizing b tail with
  | refl i x =>
    subst i
    have lim : x<512 := avoid 512 (by decide) (by decide) 512 x (by decide) (.refl _ _)
    cases tail with
    | nil =>
      rw [valid,Bool.and_eq_true,terminal,List.all_eq_true] at g
      have h := g.2 x (List.mem_range'_1.mpr (by omega))
      change octLabel (Envelope.phase 1 0 512 x)=3 at tag
      rw [tag] at h
      exact h
    | cons c rows =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
      omega
  | @step i x z j y eq rest ih =>
    have := rest.order
    cases tail with
    | nil =>
      rw [valid,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at g
      omega
    | cons c rows =>
      rw [valid,Bool.and_eq_true,Bool.and_eq_true] at g
      have later : Avoid (i+1) z := by
        intro C div size k v t p
        exact avoid C div size k v t (.step eq p)
      exact backward (by omega) (ceiling (by omega) avoid) eq g.1.2 (ih time tag later high g.2)

private theorem useRows (g : valid 0 b tail=true)
    (small : x≤140) (tag : Tagged 1 1 0 i x)
    (p : Path 1 i x 512 y) (avoid : Avoid i x) : y≤140 := by
  by_cases done : y≤140
  · exact done
  obtain ⟨row,rows,validRow⟩ := locate g (Nat.zero_le _) p.order
  have bad := trace p rfl ((fromPath p).tagged tag) avoid (by omega) validRow
  have low : 140<row.lo := by
    cases rows <;> simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at validRow <;> omega
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at bad
  omega

/-- Masks at clocks 294 through 512, least significant bit first.
    The earlier rows are empty. Lean checks all required implications
    independently of the generator in verify_third_base.py. -/
private def rows : List Row := [
  ⟨291,292,0x1⟩,
  ⟨289,290,0x1⟩,
  ⟨284,285,0x1⟩,
  ⟨287,288,0x1⟩,
  ⟨292,293,0x1⟩,
  ⟨293,295,0x3⟩,
  ⟨295,298,0x5⟩,
  ⟨295,299,0x9⟩,
  ⟨296,298,0x3⟩,
  ⟨291,299,0x85⟩,
  ⟨287,295,0x91⟩,
  ⟨292,300,0x83⟩,
  ⟨294,302,0x85⟩,
  ⟨294,305,0x409⟩,
  ⟨295,303,0x83⟩,
  ⟨290,305,0x4285⟩,
  ⟨286,301,0x4891⟩,
  ⟨284,299,0x4183⟩,
  ⟨279,294,0x4285⟩,
  ⟨275,297,0x204891⟩,
  ⟨273,295,0x20c183⟩,
  ⟨268,297,0x10a14285⟩,
  ⟨264,300,0x812244891⟩,
  ⟨255,298,0x4083060c181⟩,
  ⟨250,293,0x40850a14285⟩,
  ⟨246,289,0x40912244891⟩,
  ⟨244,280,0x83060c183⟩,
  ⟨253,289,0x810a14285⟩,
  ⟨263,292,0x10244891⟩,
  ⟨268,297,0x1020c183⟩,
  ⟨270,299,0x10214285⟩,
  ⟨270,302,0x81224489⟩,
  ⟨271,307,0x81060c183⟩,
  ⟨268,309,0x102142850a1⟩,
  ⟨266,312,0x204891224489⟩,
  ⟨268,324,0x81060c183060c1⟩,
  ⟨271,326,0x42850a142850a1⟩,
  ⟨276,329,0x12244891224489⟩,
  ⟨277,328,0x60c183060c183⟩,
  ⟨279,331,0xa142850a14285⟩,
  ⟨279,332,0x12244891224489⟩,
  ⟨280,331,0x60c183060c183⟩,
  ⟨275,327,0xa142850a14285⟩,
  ⟨278,332,0x22448912244891⟩,
  ⟨283,334,0x60c183060c183⟩,
  ⟨285,337,0xa142850a14285⟩,
  ⟨285,338,0x12244891224489⟩,
  ⟨286,337,0x60c183060c183⟩,
  ⟨288,340,0xa142850a14285⟩,
  ⟨284,338,0x22448912244891⟩,
  ⟨282,333,0x60c183060c183⟩,
  ⟨284,336,0xa142850a14285⟩,
  ⟨287,341,0x22448912244891⟩,
  ⟨292,343,0x60c183060c183⟩,
  ⟨294,346,0xa142850a14285⟩,
  ⟨294,347,0x12244891224489⟩,
  ⟨295,346,0x60c183060c183⟩,
  ⟨292,347,0x42850a142850a1⟩,
  ⟨290,343,0x12244891224489⟩,
  ⟨292,348,0x83060c183060c1⟩,
  ⟨295,350,0x42850a142850a1⟩,
  ⟨300,353,0x12244891224489⟩,
  ⟨301,352,0x60c183060c183⟩,
  ⟨303,355,0xa142850a14285⟩,
  ⟨303,356,0x12244891224489⟩,
  ⟨304,355,0x60c183060c183⟩,
  ⟨299,351,0xa142850a14285⟩,
  ⟨302,356,0x22448912244891⟩,
  ⟨307,358,0x60c183060c183⟩,
  ⟨309,361,0xb142850a14285⟩,
  ⟨309,362,0x16244891224489⟩,
  ⟨310,363,0x160c183060c183⟩,
  ⟨307,362,0x62850a142850a1⟩,
  ⟨305,363,0x216244891224489⟩,
  ⟨300,359,0x48b060c183060c1⟩,
  ⟨303,364,0x1062850a142850a1⟩,
  ⟨301,366,0x10b12244891224481⟩,
  ⟨303,369,0x20583060c183060c1⟩,
  ⟨306,367,0x1162850a142850a1⟩,
  ⟨304,369,0x10b16244891224481⟩,
  ⟨299,365,0x2458b060c18306081⟩,
  ⟨295,363,0x83162850a14285081⟩,
  ⟨293,358,0x10b16244891224481⟩,
  ⟨295,361,0x2058b160c183060c1⟩,
  ⟨298,359,0x1162c58a142850a1⟩,
  ⟨296,361,0x10b162c5891224489⟩,
  ⟨291,364,0x102c58b162c183060c1⟩,
  ⟨287,362,0x408b162c58b142850a1⟩,
  ⟨285,357,0x818b162c58b1224489⟩,
  ⟨279,353,0x2058b162c58b060c183⟩,
  ⟨267,344,0x1162c58b162850a14285⟩,
  ⟨270,353,0x40c58b162c48912244891⟩,
  ⟨275,356,0x102c58b160c183060c183⟩,
  ⟨277,361,0x81162c58a142850a14285⟩,
  ⟨277,363,0x2062c58b12244891224489⟩,
  ⟨278,366,0x8162c58b060c183060c183⟩,
  ⟨280,371,0x408b162c58a142850a14285⟩,
  ⟨276,373,0x103162c58b122448912244891⟩,
  ⟨274,376,0x2058b162c58b060c183060c183⟩,
  ⟨276,388,0x81162c58b162c50a142850a14285⟩,
  ⟨279,390,0x62c58b162c58b122448912244891⟩,
  ⟨284,393,0x162c58b162c58b060c183060c183⟩,
  ⟨286,394,0xb162c58b162c58a142850a14285⟩,
  ⟨286,395,0x162c58b162c58b12244891224489⟩,
  ⟨287,396,0x162c58b162c58b060c183060c183⟩,
  ⟨284,395,0x62c58b162c58b142850a142850a1⟩,
  ⟨282,391,0x162c58b162c58b12244891224489⟩,
  ⟨284,396,0x8b162c58b162c583060c183060c1⟩,
  ⟨287,398,0x62c58b162c58b142850a142850a1⟩,
  ⟨292,401,0x162c58b162c58b12244891224489⟩,
  ⟨293,402,0x162c58b162c58b060c183060c183⟩,
  ⟨295,403,0xb162c58b162c58a142850a14285⟩,
  ⟨295,404,0x162c58b162c58b12244891224489⟩,
  ⟨296,403,0x62c58b162c58b160c183060c183⟩,
  ⟨291,399,0xb162c58b162c58a142850a14285⟩,
  ⟨294,404,0x22c58b162c58b162448912244891⟩,
  ⟨299,406,0x62c58b162c58b160c183060c183⟩,
  ⟨301,409,0xb162c58b162c58a142850a14285⟩,
  ⟨301,410,0x162c58b162c58b12244891224489⟩,
  ⟨302,411,0x162c58b162c58b060c183060c183⟩,
  ⟨304,412,0xb162c58b162c58a142850a14285⟩,
  ⟨300,411,0x62c58b162c58b122448912244891⟩,
  ⟨298,407,0x162c58b162c58b060c183060c183⟩,
  ⟨300,412,0x8b162c58b162c50a142850a14285⟩,
  ⟨303,414,0x62c58b162c58b122448912244891⟩,
  ⟨308,417,0x162c58b162c58b060c183060c183⟩,
  ⟨310,418,0xb162c58b162c58a142850a14285⟩,
  ⟨310,419,0x162c58b162c58b12244891224489⟩,
  ⟨311,420,0x162c58b162c58b160c183060c183⟩,
  ⟨308,419,0x62c58b162c58b162850a142850a1⟩,
  ⟨306,415,0x162c58b162c58b16244891224489⟩,
  ⟨308,420,0x8b162c58b162c58b060c183060c1⟩,
  ⟨311,422,0x62c58b162c58b162c50a142850a1⟩,
  ⟨309,425,0xb162c58b162c58b16244891224481⟩,
  ⟨311,426,0x58b162c58b162c58b060c183060c1⟩,
  ⟨314,427,0x162c58b162c58b162c50a142850a1⟩,
  ⟨312,426,0x3162c58b162c58b162c4891224489⟩,
  ⟨307,427,0x858b162c58b162c58b160c183060c1⟩,
  ⟨303,423,0x9162c58b162c58b162c50a142850a1⟩,
  ⟨308,428,0x83162c58b162c58b162c4891224489⟩,
  ⟨309,430,0x10b162c58b162c58b162c583060c183⟩,
  ⟨311,433,0x2058b162c58b162c58b162c50a14285⟩,
  ⟨311,431,0x8b162c58b162c58b162c58b1224489⟩,
  ⟨312,433,0x10b162c58b162c58b162c58b160c183⟩,
  ⟨307,429,0x2458b162c58b162c58b162c58b14285⟩,
  ⟨303,427,0x83162c58b162c58b162c58b162c5891⟩,
  ⟨301,422,0x10b162c58b162c58b162c58b162c583⟩,
  ⟨303,425,0x2058b162c58b162c58b162c58b162c5⟩,
  ⟨303,423,0x8b162c58b162c58b162c58b162c589⟩,
  ⟨298,425,0x42c58b162c58b162c58b162c58b162c1⟩,
  ⟨294,428,0x2058b162c58b162c58b162c58b162c58a1⟩,
  ⟨292,426,0x20458b162c58b162c58b162c58b162c589⟩,
  ⟨287,421,0x2062c58b162c58b162c58b162c58b162c1⟩,
  ⟨283,417,0x2058b162c58b162c58b162c58b162c58b1⟩,
  ⟨274,408,0x22c58b162c58b162c58b162c58b162c58b⟩,
  ⟨276,417,0x103162c58b162c58b162c58b162c58b162c5⟩,
  ⟨279,420,0x102c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨284,425,0x1022c58b162c58b162c58b162c58b162c58b⟩,
  ⟨285,427,0x2062c58b162c58b162c58b162c58b162c58b⟩,
  ⟨286,430,0x8162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨287,435,0x81162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨284,437,0x103162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨282,440,0x2058b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨284,452,0x81162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨287,454,0x62c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨292,457,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨293,458,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨294,459,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨295,460,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨292,459,0x62c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨290,455,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨292,460,0x8b162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨295,462,0x62c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨300,465,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨301,466,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨302,467,0x162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨299,468,0x162c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨297,467,0x3162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨292,463,0x58b162c58b162c58b162c58b162c58b162c58b162c1⟩,
  ⟨295,468,0x1162c58b162c58b162c58b162c58b162c58b162c58a1⟩,
  ⟨300,470,0x3162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨301,473,0xb162c58b162c58b162c58b162c58b162c58b162c583⟩,
  ⟨303,474,0x58b162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨303,475,0xb162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨298,476,0x2c58b162c58b162c58b162c58b162c58b162c58b162c1⟩,
  ⟨294,475,0x18b162c58b162c58b162c58b162c58b162c58b162c58a1⟩,
  ⟨292,471,0x58b162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨294,476,0x22c58b162c58b162c58b162c58b162c58b162c58b162c1⟩,
  ⟨297,478,0x18b162c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨295,481,0x2c58b162c58b162c58b162c58b162c58b162c58b162c581⟩,
  ⟨290,482,0xb162c58b162c58b162c58b162c58b162c58b162c58b16281⟩,
  ⟨286,483,0x162c58b162c58b162c58b162c58b162c58b162c58b162c5881⟩,
  ⟨284,484,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c581⟩,
  ⟨279,483,0xc58b162c58b162c58b162c58b162c58b162c58b162c58b16281⟩,
  ⟨275,479,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c5891⟩,
  ⟨273,484,0x458b162c58b162c58b162c58b162c58b162c58b162c58b162c583⟩,
  ⟨268,486,0x3162c58b162c58b162c58b162c58b162c58b162c58b162c58b16285⟩,
  ⟨264,489,0x162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5891⟩,
  ⟨255,490,0x58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c181⟩,
  ⟨250,491,0x162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b16285⟩,
  ⟨246,492,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨244,491,0x62c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨239,487,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨239,492,0x1162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨234,494,0xc58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c1⟩,
  ⟨230,497,0x58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1⟩,
  ⟨228,498,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c589⟩,
  ⟨223,499,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c1⟩,
  ⟨212,500,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5881⟩,
  ⟨203,499,0xc58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c581⟩,
  ⟨191,495,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b16281⟩,
  ⟨187,500,0x1162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5891⟩,
  ⟨185,502,0x18b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b⟩,
  ⟨180,505,0x162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨176,506,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨167,507,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c581⟩,
  ⟨162,508,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5⟩,
  ⟨151,509,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b1⟩,
  ⟨142,510,0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b⟩]

private def blank : Row := ⟨141,141,0⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem verified : valid 0 blank (List.replicate 293 blank ++ rows)=true := by
  decide +kernel

theorem base {i x y : Nat} (small : x≤140) (tag : Tagged 1 1 0 i x)
    (path : Path 1 i x 512 y)
    (avoid : ∀ C, 64 ∣ C → C≤512 → ∀ t v, t≤C → Path 1 i x t v → v<C) :
    y≤140 :=
  useRows verified small tag path avoid

end Classification.Octal.Third

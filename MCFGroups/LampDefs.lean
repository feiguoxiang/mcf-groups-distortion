/-
  The lamplighter groups `C_p ≀ ℤ`: the word problem, the witness words, and the notions
  used in the proof that the word problem is not multiple context-free.

  A word over the letters `a`, `A`, `t`, `T` acts on a pair (lamp configuration, head
  position): `a` adds one to the lamp under the head, `A` subtracts one, `t` moves the head
  one step to the right and `T` one step to the left.  The lamps take values modulo `p`.
-/
import MCFGroups.MCFG

namespace MCFGroups.Lamp

/-- The four letters: the generators `a`, `t` and their inverses `A`, `T`. -/
inductive LSym where
  | a | A | t | T
  deriving DecidableEq, Repr

/-- The displacement of the head: the number of `t` minus the number of `T`. -/
def disp : List LSym → Int
  | [] => 0
  | .a :: w => disp w
  | .A :: w => disp w
  | .t :: w => disp w + 1
  | .T :: w => disp w - 1

/-- `lampFrom w z y` is the total change of the lamp at position `y` when `w` is read with
    the head starting at position `z`. -/
def lampFrom : List LSym → Int → Int → Int
  | [], _, _ => 0
  | .a :: w, z, y => (if z = y then 1 else 0) + lampFrom w z y
  | .A :: w, z, y => (if z = y then -1 else 0) + lampFrom w z y
  | .t :: w, z, y => lampFrom w (z + 1) y
  | .T :: w, z, y => lampFrom w (z - 1) y

/-- The word problem of `C_p ≀ ℤ` with respect to the generators `a`, `t`: the head returns
    to its starting position and every lamp is changed by a multiple of `p`. -/
def LampWP (p : Nat) (w : List LSym) : Prop :=
  disp w = 0 ∧ ∀ y : Int, (p : Int) ∣ lampFrom w 0 y

/-! ### The witness words -/

/-- The cell `(i, j)`: `a^{b i j} t`. -/
def cell (b : Nat → Nat → Nat) (i j : Nat) : List LSym :=
  List.replicate (b i j) LSym.a ++ [LSym.t]

/-- The outward half of the `i`-th pass: the cells `(i, 0), …, (i, n-1)`. -/
def passX (b : Nat → Nat → Nat) (n i : Nat) : List LSym :=
  (List.range n).flatMap (cell b i)

/-- The `i`-th pass: out over `n` cells and back. -/
def pass (b : Nat → Nat → Nat) (n i : Nat) : List LSym :=
  passX b n i ++ List.replicate n LSym.T

/-- The witness word: `P` passes over `n` columns. -/
def wb (b : Nat → Nat → Nat) (P n : Nat) : List LSym :=
  (List.range P).flatMap (pass b n)

/-- The matrix of a vector `v` of length `(P - 1) * n`: the rows `0, …, P - 2` are read off
    from `v`, and the last row makes every column sum divisible by `p`. -/
def bOf (p n P : Nat) (v : List Nat) (i j : Nat) : Nat :=
  if i + 1 < P then v.getD (i * n + j) 0
  else (p - ((List.range (P - 1)).map (fun i' => v.getD (i' * n + j) 0)).sum % p) % p

/-! ### Factorisations -/

/-- One segment of a factorisation: an arc `u`, the word `r` that replaces it, and the
    context piece `g` that follows. -/
structure Seg where
  u : List LSym
  r : List LSym
  g : List LSym

/-- The word `g₀ u₁ g₁ ⋯ u_m g_m`. -/
def weaveU (g0 : List LSym) (segs : List Seg) : List LSym :=
  g0 ++ segs.flatMap (fun s => s.u ++ s.g)

/-- The word `g₀ r₁ g₁ ⋯ r_m g_m`, in which every arc is replaced. -/
def weaveR (g0 : List LSym) (segs : List Seg) : List LSym :=
  g0 ++ segs.flatMap (fun s => s.r ++ s.g)

/-- The number of letters `t` in the arcs. -/
def arcT (segs : List Seg) : Nat := (segs.map (fun s => s.u.count LSym.t)).sum

/-- The total length of the replacement words. -/
def repLen (segs : List Seg) : Nat := (segs.map (fun s => s.r.length)).sum

/-- The combinatorial core of the theorem, without grammars: for all constants there is a
    word of the word problem with many letters `t` such that no factorisation into at most
    `k` arcs of intermediate size and context pieces stays in the word problem when the
    arcs are replaced by words of bounded total length. -/
def Core (p : Nat) : Prop :=
  ∀ (k c R0 C1 : Nat), 1 ≤ c →
    ∃ w : List LSym, LampWP p w ∧ 1 ≤ w.count LSym.t ∧ 6 * R0 ≤ w.count LSym.t ∧
      ∀ (g0 : List LSym) (segs : List Seg), segs.length ≤ k → weaveU g0 segs = w →
        w.count LSym.t ≤ c * arcT segs → 3 * arcT segs ≤ 2 * w.count LSym.t →
        repLen segs ≤ C1 → ¬ LampWP p (weaveR g0 segs)

/-! ### Shapes

The skeleton of a word is what remains when the letters `a`, `A` are deleted.  The skeleton
of `wb b P n` is `(tⁿ Tⁿ)^P`, whatever `b` is; the cell `(i, j)` ends with the letter at
skeleton position `2 * n * i + j`.  The shape of a factorisation records the skeleton
lengths of its factors and the replacement words; it does not depend on `b`. -/

/-- The length of the skeleton. -/
def sk (w : List LSym) : Nat := w.count LSym.t + w.count LSym.T

/-- A shape: the skeleton length of `g₀`, and for every segment the skeleton length of the
    arc, the replacement word and the skeleton length of the context piece. -/
abbrev Shape := Nat × List (Nat × List LSym × Nat)

/-- The shape of a factorisation. -/
def shapeOf (g0 : List LSym) (segs : List Seg) : Shape :=
  (sk g0, segs.map (fun s => (sk s.u, s.r, sk s.g)))

/-- The displacement of the first `s` letters of the skeleton `(tⁿ Tⁿ)^P`. -/
def dS (n s : Nat) : Int :=
  if s % (2 * n) ≤ n then ((s % (2 * n) : Nat) : Int) else ((2 * n - s % (2 * n) : Nat) : Int)

/-- The context pieces after skeleton position `s`, as triples (start, end, shift): the
    piece occupies the skeleton positions `start ≤ · < end`, and in the word with replaced
    arcs it is read with the head shifted by `shift`. -/
def piecesFrom (n : Nat) : Nat → Int → List (Nat × List LSym × Nat) → List (Nat × Nat × Int)
  | _, _, [] => []
  | s, δ, (a, r, c) :: es =>
    (s + a, s + a + c, δ + disp r - (dS n (s + a) - dS n s)) ::
      piecesFrom n (s + a + c) (δ + disp r - (dS n (s + a) - dS n s)) es

/-- All context pieces of a shape. -/
def pieces (n : Nat) (κ : Shape) : List (Nat × Nat × Int) :=
  (0, κ.1, 0) :: piecesFrom n κ.1 0 κ.2

/-- The arcs after skeleton position `s`, as pairs (start, end). -/
def arcsFrom : Nat → List (Nat × List LSym × Nat) → List (Nat × Nat)
  | _, [] => []
  | s, (a, _, c) :: es => (s, s + a) :: arcsFrom (s + a + c) es

/-- All arcs of a shape. -/
def arcs (κ : Shape) : List (Nat × Nat) := arcsFrom κ.1 κ.2

/-- The exceptional lamp positions of a shape: for every context piece, the columns of its
    two ends, shifted by the shift of the piece. -/
def excs (n : Nat) (κ : Shape) : List Int :=
  (pieces n κ).flatMap (fun pc =>
    [((pc.1 % (2 * n) : Nat) : Int) + pc.2.2, ((pc.2.1 % (2 * n) : Nat) : Int) + pc.2.2])

/-- The number of cells whose skeleton position lies in `st ≤ · < en`. -/
def cellsIn (P n st en : Nat) : Nat :=
  ((List.range P).map (fun i =>
    (List.range n).countP (fun j => decide (st ≤ 2 * n * i + j ∧ 2 * n * i + j < en)))).sum

/-- The difference of the entries of two matrices in column `j`, summed over the cells of
    that column whose skeleton position lies in `st ≤ · < en`. -/
def colDiff (b b' : Nat → Nat → Nat) (P n st en : Nat) (j : Int) : Int :=
  if 0 ≤ j ∧ j < (n : Int) then
    ((List.range P).map (fun i =>
      if st ≤ 2 * n * i + j.toNat ∧ 2 * n * i + j.toNat < en then
        (b i j.toNat : Int) - (b' i j.toNat : Int)
      else 0)).sum
  else 0

/-- The vector `v` is bad for the shape `κ`: the witness word of `v` has a factorisation of
    shape `κ` with at most `k` arcs of intermediate size whose replacement lies in the word
    problem. -/
def Bad (p k c P n : Nat) (κ : Shape) (v : List Nat) : Prop :=
  ∃ (g0 : List LSym) (segs : List Seg), shapeOf g0 segs = κ ∧ segs.length ≤ k ∧
    weaveU g0 segs = wb (bOf p n P v) P n ∧
    P * n ≤ c * arcT segs ∧ 3 * arcT segs ≤ 2 * (P * n) ∧
    LampWP p (weaveR g0 segs)

end MCFGroups.Lamp

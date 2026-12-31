# What the checks establish

The [paper](manuscript/paper.pdf) gives the mathematical arguments. The [Lean file](lean/Rectangles.lean) proves the exact combinatorial identity on arbitrary finite lattice sets, its consequence for thin strips, and selected steps of the analysis. **Theorems 1, 3 and 4 and Corollary 2 are not fully formalized.** Proposition 11 is a paper proof. The Python calculations are separate tests.

## Lean environment

The tested versions are [Lean 4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The dependency revisions also appear in this [pinned manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json). No conjecture file or remote verifier is required.

From a prepared project with those Lean and Mathlib versions and compiled dependencies, set the absolute path to this archive's extracted directory and run

~~~sh
src=/absolute/path/to/convex-lattice-rectangles-1.0.0
lake env lean --version
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false "$src/lean/Rectangles.lean"
~~~

With the same Lean and dependency search path already active, the direct command from the archive root is

~~~sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false lean/Rectangles.lean
~~~

Expect exit status zero. The 20 embedded `#print axioms` queries should each report just `propext`, `Classical.choice` and `Quot.sound`. The file declares no axioms, uses no `sorry` or `admit` and calls no `native_decide`. Trust includes the standard Lean kernel and runtime and the imported compiled libraries. This is local checking with the pinned toolchain. No external verifier or independent human review is claimed.

For a separate replay on Linux with the same dependency path active, use a new empty output directory. This checks the new module declarations against the imported environment using the same Lean kernel. It does not rebuild the dependencies or supply an independent implementation of the kernel.

~~~sh
out=$(mktemp -d)
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false \
  -R lean -o "$out/Rectangles.olean" lean/Rectangles.lean
LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH" leanchecker --verbose Rectangles
~~~

Look for `replaying Rectangles` and a zero exit code. The output directory is disposable.

## Definitions and exact counting

All names below are in `LatticeRect`. A point is a pair of integers. An unordered candidate `s` is a finite set of points. `IsRect s` requires a labeling by four pairwise distinct points with equal diagonal midpoints and equal squared diagonal lengths. The midpoint tests use coordinate sums, so half-integral midpoints are allowed. `angle_iff` proves that under the midpoint equations the equal-length test is equivalent to the zero dot product of adjacent sides.

Independently, a `Legal` code consists of an origin, a signed primitive vector $u$ with coordinate gcd one, and two nonzero signed integers $k,l$. Its sides are $ku,lJu$ where $J$ is the left quarter turn. `Reps s` consists of codes with that exact set of corners. `Shapes P` is the family of unordered rectangles contained in `P`. `AllCodes P` contains all legal codes whose four points lie in `P`.

The theorem `count_checked : CountClaim` uses the following statement directly from the file.

~~~lean
def CountClaim : Prop :=
  (∀ s, (IsRect s ↔ Nonempty (Reps s)) ∧ (IsRect s → Nonempty (Bits ≃ Reps s))) ∧
  ∀ P, Finite (Shapes P) ∧ Finite (AllCodes P) ∧
    (∀ [Fintype (Shapes P)] [Fintype (AllCodes P)],
      Fintype.card (AllCodes P) = 16 * Fintype.card (Shapes P))
~~~

Here `Bits` is a product of four copies of `Bool`. `fromCode` gives validity, `normal` gives the integral normal parameter, `labelings` and `sixteen` construct the fiber equivalences, and `counted` gives the total equivalence. Finiteness is proved before taking cardinalities. No convexity, positive size, general position or counting estimate is assumed. This supplies the factor 16 in Section 2 for squares and nonsquares alike.

Three further theorems use the real projection onto **any** unit normal and a closed interval $[t,t+w]$. Given a legal code in the strip, `primitive_band` proves $1\le |u|^2\le w^2$ from the two projected diagonals. `band_axes` forces a zero coordinate of $u$ when $w^2<2$. For $0\le w<1$, `thin_empty` invokes `count_checked` and proves `IsEmpty (Shapes P)` for any finite `P` in that strip.

## Other checked steps

| Paper | Lean theorem | Input and conclusion |
| --- | --- | --- |
| Theorem 4 | `sides_checked` | For $0<w\le L$, nonnegative $s\le c$ with $s^2+c^2=1$, and nonnegative $a\le L,as\le w,bc\le w$, proves $ab(w+Ls)\le4Lw^2$. |
| Theorem 4 | `grid_bracket` | For any finite rectangular array of cells with nonnegative samples, assume each cell average lies between the ordered diagonal samples. The error of sampling at the upper right is nonnegative and bounded by the two axis sums. This proves the telescoping comparison. |
| Proposition 6 | `diagonal_rotation` | Proves the four real coordinate identities for the two rotated endpoints assuming $c^2+s^2=1$. |
| Proposition 6 | `section_exact` | For $c,s>0$, $c^2+s^2=1$, $\max(c,s)\le x\le1$, identifies the interval defined by six inequalities on $y$, proves its length positive and the slope expression negative. |
| Proposition 6 | `ellipse_checked` | For a real symmetric matrix with positive first diagonal entry and determinant one, the two quadratic sublevel conditions after a quarter turn imply membership in the unit disk. |
| Proposition 6 | `orbit_bridge` | Assumes the equal-area intersection bounds, maximal overlap at the center, intersection comparison and triangle bound. Deduces unnormalized disk distance at most $3\eta$. |
| Theorem 1 | `stability_transfer` | Conditional scalar implication from the upper bounds for counting and summing, the continuous penalty and the disk lower bound to the two normalized inequalities. Here $H$ represents $\log N$. |
| Lemma 9 | `slice_length`, `reflected_gap` | Derives the exact squared-radius identity and two-sided error bounds for a length $l$ given $0\le l\le2\eta$ and a radial error bounded by $\eta l$. |
| Lemma 9 | `escape_strip` | For $u\le x,v\le y$, a strict squared-radius drop bound in terms of the coordinate displacements forces $x+u<\eta$ or $y+v<\eta$. |
| Lemma 10 | `theta_positive` | From $A_0\ge1$, $0<A_2<1/3$, $A_4\ge A_2$ proves $2A_4A_0-6A_2^2>0$. |
| Section 6 | `fourth_mode` | For positive circle and lattice constants, checks the signed optimizer, positive gain and exact quadratic loss with $q_4=160/3$. |
| Section 6 | `mode_gap`, `spectral_gap` | Completes the square for one positive weight and gives the quantitative gap for every finite array with a common positive lower weight bound. |
| Section 6 | `scale_bound`, `opposite_pair` | From a quadratic loss, linear gain and tolerance $e/H$ proves $(cHm)^2\le L^2+2ce$ for $c,H>0$. Separately proves the antipodal scalar inequality used for best translation. |

The hypotheses in the table must still be justified in applications. The Lean file does not establish the lattice discrepancy bounds, angular or area integrals, rearrangement and stability theorems, Pick's theorem, limiting finite parts, uniform variational estimates, Fourier or Poisson arguments, attainment at a prescribed cardinality, or the limiting optimization. None of these is added as an axiom.

## Independent calculations

The [commands in the README](README.md#reproduce) use only Python's standard library. Keep assertions enabled. The [reference files](checks/expected) contain the output of the longer counting command and the two numerical scripts.

- `counts.py` compares midpoint and squared-length grouping against signed sides and a separate bitset count. Tests include every subset of a $3\times3$ grid, two-layer strips, and the 324-point exchange. The rational gauge check bounds the discarded exterior and certifies a strict gap after the last selected point. The script regenerates the figure instructions in memory and compares them with [example.tex](manuscript/example.tex).
- `coefficients.py` compares the square-grid second coefficient from the paper's finite parts with [Babichev and Babichev, Theorem 22](https://arxiv.org/pdf/2604.22456v2#page=18). It compares the fourth harmonic with a Gaussian sum and checks an ellipse by chord overlap. The displayed partial gain uses eight modes and finite radial cutoffs.
- `chords.py` integrates squared lengths of intersections of two parallel chords. This avoids the reflected-corner calculation of Lemma 9. Both angular resolution and mesh matter. The coarsest row grid visibly loses precision at the smallest perturbation.

Only the discrete checks use exact counts. The floating-point tables give neither rigorous coefficient intervals nor evidence for a specific finite extremizer.

# Rectangles in convex lattice sets

[中文](README.zh.md) · [Paper](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [Lean source](lean/Rectangles.lean) · [Verification scope](VERIFICATION.md)

An 18-by-18 grid gives 45,665 rectangles. A disk with the same number of points can give 45,534. Changing just 11 of the disk's points by a fourfold deformation raises that count to 46,086. Figure 1 shows the exchange. These exact examples do not identify the winner for 324 points.

For a set of $N$ points of the square lattice containing every lattice point of its convex hull, count unordered nondegenerate rectangles in all directions, including squares. The paper derives

$$M(N)=\frac{3}{\pi^3}N^2\log N+O(N^2).$$

The earlier square-grid coefficient is due to [Babichev and Babichev](https://arxiv.org/pdf/2604.22456v2#page=18). Here the shape may change with $N$. The argument gives a uniform estimate even for thin regions and a quadratic penalty for area distance from a disk. A sequence reaches the optimum in relative terms exactly when the convex hulls, rescaled to unit area and translated, converge in area to a disk. For $N=k^2$ the limiting disk-to-grid ratio is about 1.07744.

The paper also derives the next two terms. A disk achieves the first two. The positive gap at order $N^2/\log N$ comes from lattice directions. After this third term the remaining error is bounded by $O(N^2/(\log N)^{6/5})$. The rescaled boundary displacement of maximizers converges in mean square to an explicit function with square symmetry. Proposition 11 gives a quantitative area estimate for all noncollinear sets in the class. The proof does not cover arbitrary deletions, and the error terms give no specific crossover size.

## Reproduce

Python 3.11 or later, standard library only for these checks. Run from the repository root with assertions enabled.

~~~sh
python -B checks/counts.py
python -B checks/counts.py --compare
python -B checks/coefficients.py
python -B checks/chords.py
~~~

The first command verifies the examples, including the source of Figure 1. The second also counts larger samples and the fourfold deformation. The last two give floating-point diagnostics on the coefficients and a separate calculation by overlapping parallel chords. [Expected outputs](checks/expected) distinguish exact integers from numerical checks. Small last-digit differences across math libraries are possible.

Lean 4.33.1 proves the sixteen-to-one counting identity, the width constraint in an arbitrary strip and selected lemmas. The general asymptotic theorems and the variational arguments remain paper proofs. The [verification notes](VERIFICATION.md) give commands, assumptions and the exact scope of the checks. For a clean PDF rebuild, first obtain the pinned upstream style as described in [BUILD.md](manuscript/BUILD.md), then use the supplied scripts. A ready-to-read PDF is included.

## Status and reuse

This preprint has not been peer reviewed. Independent human review is still needed. OpenAI Codex contributed to the derivations, literature review, writing, code and verification.

Please cite *The Disk Limit for Rectangles in Convex Lattice Sets*, [version 1.0.0](https://github.com/Myles-Math-Research/convex-lattice-rectangles/releases/tag/v1.0.0), 2026.

- Original Python code under [checks](checks) and Lean source under [lean](lean) use the [MIT license](LICENSE-CODE).
- Original manuscript text, figure, documentation and example output are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Retain the attribution, link the license and indicate changes.
- The manuscript build helpers and starter retain their [own MIT notice](manuscript/STYLE-LICENSE). The external JMLR style, Lean, Mathlib, fonts and other dependencies retain their upstream terms. The repository and portable archive omit the external style file. References are credited to their authors.

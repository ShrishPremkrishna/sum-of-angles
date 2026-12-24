# Checks for dimensions 39 to 75

These two programs are the part of the proof of Theorem 1.5 that is **not** verified in Lean. For dimensions up to 38 they are not needed: there the [Lean proof](../lean/README.md) is complete.

| File | What it proves |
|---|---|
| [check.cpp](check.cpp) | Proposition 4.2, the inequality for three lines for d = 75, by interval arithmetic on 69675 boxes. Appendix A of the paper explains it |
| [matrices.py](matrices.py) | Lemma 4.5, the positivity of four matrices for each d = 25, ..., 75, with rational numbers |
| [rows.txt](rows.txt) | the numbers of Table 1 |

To run both, which takes about ten seconds:

    make

It needs `clang++` or another C++17 compiler and Python 3, and no libraries. The first program must end with `All charts certified.`, the second with `All matrices are positive definite.` The compiler must not use fast math or fused operations. The `Makefile` sets the flags for this.

As a test, `make test` runs the first program for d = 24 too, where Lean proves the same inequality.

The code is under the [MIT license](../lean/LICENSE).
